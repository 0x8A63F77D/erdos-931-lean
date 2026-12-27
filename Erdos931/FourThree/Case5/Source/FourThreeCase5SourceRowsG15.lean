module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock78Enum :
    case5RangeCheck case5RowBlockCheck 78 1 = true :=
  case5BoundedRows_check 78 (by decide +kernel)

private theorem case5SourceBlock78RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry183.2)))) = true := by decide +kernel

theorem case5SourceBlock78RowsPart0Item0 : case5RowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock78KeysPart0Item0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock78RowsPart0Item1 : case5RowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock78KeysPart0Item1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock78RowsPart0Item2 : case5RowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock78KeysPart0Item2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock78RowsPart0Item3 : case5RowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock78KeysPart0Item3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock78RowsPart0 : case5RowsForBlock78Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part0, List.all_cons, List.all_nil, case5SourceBlock78RowsPart0Item0, case5SourceBlock78RowsPart0Item1, case5SourceBlock78RowsPart0Item2, case5SourceBlock78RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart0 :
    case5RowsForBlock78Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart0Item0 (case5BoolAndTrue case5SourceBlock78KeysPart0Item1 (case5BoolAndTrue case5SourceBlock78KeysPart0Item2 (case5BoolAndTrue case5SourceBlock78KeysPart0Item3 rfl))))

theorem case5SourceBlock78RowsPart1Item0 : case5RowOk ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock78KeysPart1Item0 : decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock78RowsPart1Item1 : case5RowOk ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock78KeysPart1Item1 : decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock78RowsPart1Item2 : case5RowOk ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock78KeysPart1Item2 : decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock78RowsPart1Item3 : case5RowOk ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock78KeysPart1Item3 : decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183 (by decide))

theorem case5SourceBlock78RowsPart1 : case5RowsForBlock78Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part1, List.all_cons, List.all_nil, case5SourceBlock78RowsPart1Item0, case5SourceBlock78RowsPart1Item1, case5SourceBlock78RowsPart1Item2, case5SourceBlock78RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart1 :
    case5RowsForBlock78Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart1Item0 (case5BoolAndTrue case5SourceBlock78KeysPart1Item1 (case5BoolAndTrue case5SourceBlock78KeysPart1Item2 (case5BoolAndTrue case5SourceBlock78KeysPart1Item3 rfl))))

private theorem case5SourceBlock78RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry184.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry189.2))) && (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry190.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry191.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry192.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry193.2)))) = true := by decide +kernel

theorem case5SourceBlock78RowsPart2Item0 : case5RowOk ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock78KeysPart2Item0 : decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184 (by decide))

theorem case5SourceBlock78RowsPart2Item1 : case5RowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock78KeysPart2Item1 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock78RowsPart2Item2 : case5RowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock78KeysPart2Item2 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock78RowsPart2Item3 : case5RowOk ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock78KeysPart2Item3 : decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock78RowsPart2 : case5RowsForBlock78Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part2, List.all_cons, List.all_nil, case5SourceBlock78RowsPart2Item0, case5SourceBlock78RowsPart2Item1, case5SourceBlock78RowsPart2Item2, case5SourceBlock78RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart2 :
    case5RowsForBlock78Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart2Item0 (case5BoolAndTrue case5SourceBlock78KeysPart2Item1 (case5BoolAndTrue case5SourceBlock78KeysPart2Item2 (case5BoolAndTrue case5SourceBlock78KeysPart2Item3 rfl))))

theorem case5SourceBlock78RowsPart3Item0 : case5RowOk ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock78KeysPart3Item0 : decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock78RowsPart3Item1 : case5RowOk ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock78KeysPart3Item1 : decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock78RowsPart3Item2 : case5RowOk ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock78KeysPart3Item2 : decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192 (by decide))

theorem case5SourceBlock78RowsPart3Item3 : case5RowOk ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock78KeysPart3Item3 : decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193 (by decide))

theorem case5SourceBlock78RowsPart3 : case5RowsForBlock78Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part3, List.all_cons, List.all_nil, case5SourceBlock78RowsPart3Item0, case5SourceBlock78RowsPart3Item1, case5SourceBlock78RowsPart3Item2, case5SourceBlock78RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart3 :
    case5RowsForBlock78Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart3Item0 (case5BoolAndTrue case5SourceBlock78KeysPart3Item1 (case5BoolAndTrue case5SourceBlock78KeysPart3Item2 (case5BoolAndTrue case5SourceBlock78KeysPart3Item3 rfl))))

private theorem case5SourceBlock78RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry197.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry199.2))) && (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry200.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry203.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry204.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry205.2)))) = true := by decide +kernel

theorem case5SourceBlock78RowsPart4Item0 : case5RowOk ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock78KeysPart4Item0 : decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock78RowsPart4Item1 : case5RowOk ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock78KeysPart4Item1 : decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock78RowsPart4Item2 : case5RowOk ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock78KeysPart4Item2 : decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock78RowsPart4Item3 : case5RowOk ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock78KeysPart4Item3 : decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199 (by decide))

theorem case5SourceBlock78RowsPart4 : case5RowsForBlock78Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part4, List.all_cons, List.all_nil, case5SourceBlock78RowsPart4Item0, case5SourceBlock78RowsPart4Item1, case5SourceBlock78RowsPart4Item2, case5SourceBlock78RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart4 :
    case5RowsForBlock78Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart4Item0 (case5BoolAndTrue case5SourceBlock78KeysPart4Item1 (case5BoolAndTrue case5SourceBlock78KeysPart4Item2 (case5BoolAndTrue case5SourceBlock78KeysPart4Item3 rfl))))

theorem case5SourceBlock78RowsPart5Item0 : case5RowOk ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock78KeysPart5Item0 : decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200 (by decide))

theorem case5SourceBlock78RowsPart5Item1 : case5RowOk ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock78KeysPart5Item1 : decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock78RowsPart5Item2 : case5RowOk ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock78KeysPart5Item2 : decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204 (by decide))

theorem case5SourceBlock78RowsPart5Item3 : case5RowOk ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock78KeysPart5Item3 : decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205 (by decide))

theorem case5SourceBlock78RowsPart5 : case5RowsForBlock78Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part5, List.all_cons, List.all_nil, case5SourceBlock78RowsPart5Item0, case5SourceBlock78RowsPart5Item1, case5SourceBlock78RowsPart5Item2, case5SourceBlock78RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart5 :
    case5RowsForBlock78Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart5Item0 (case5BoolAndTrue case5SourceBlock78KeysPart5Item1 (case5BoolAndTrue case5SourceBlock78KeysPart5Item2 (case5BoolAndTrue case5SourceBlock78KeysPart5Item3 rfl))))

private theorem case5SourceBlock78RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry208.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry212.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry213.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry214.2))) && (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry215.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry220.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry221.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry243.2)))) = true := by decide +kernel

theorem case5SourceBlock78RowsPart6Item0 : case5RowOk ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock78KeysPart6Item0 : decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208 (by decide))

theorem case5SourceBlock78RowsPart6Item1 : case5RowOk ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock78KeysPart6Item1 : decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock78RowsPart6Item2 : case5RowOk ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock78KeysPart6Item2 : decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock78RowsPart6Item3 : case5RowOk ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock78KeysPart6Item3 : decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock78RowsPart6 : case5RowsForBlock78Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part6, List.all_cons, List.all_nil, case5SourceBlock78RowsPart6Item0, case5SourceBlock78RowsPart6Item1, case5SourceBlock78RowsPart6Item2, case5SourceBlock78RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart6 :
    case5RowsForBlock78Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart6Item0 (case5BoolAndTrue case5SourceBlock78KeysPart6Item1 (case5BoolAndTrue case5SourceBlock78KeysPart6Item2 (case5BoolAndTrue case5SourceBlock78KeysPart6Item3 rfl))))

theorem case5SourceBlock78RowsPart7Item0 : case5RowOk ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock78KeysPart7Item0 : decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215 (by decide))

theorem case5SourceBlock78RowsPart7Item1 : case5RowOk ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock78KeysPart7Item1 : decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock78RowsPart7Item2 : case5RowOk ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock78KeysPart7Item2 : decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221 (by decide))

theorem case5SourceBlock78RowsPart7Item3 : case5RowOk ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock78KeysPart7Item3 : decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock78RowsPart7 : case5RowsForBlock78Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part7, List.all_cons, List.all_nil, case5SourceBlock78RowsPart7Item0, case5SourceBlock78RowsPart7Item1, case5SourceBlock78RowsPart7Item2, case5SourceBlock78RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart7 :
    case5RowsForBlock78Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart7Item0 (case5BoolAndTrue case5SourceBlock78KeysPart7Item1 (case5BoolAndTrue case5SourceBlock78KeysPart7Item2 (case5BoolAndTrue case5SourceBlock78KeysPart7Item3 rfl))))

private theorem case5SourceBlock78RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry244.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry245.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry246.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry247.2))) && (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry250.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry251.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry252.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry255.2)))) = true := by decide +kernel

theorem case5SourceBlock78RowsPart8Item0 : case5RowOk ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock78KeysPart8Item0 : decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244 (by decide))

theorem case5SourceBlock78RowsPart8Item1 : case5RowOk ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock78KeysPart8Item1 : decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245 (by decide))

theorem case5SourceBlock78RowsPart8Item2 : case5RowOk ((78,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry246 case5BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock78KeysPart8Item2 : decide (((78,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry246 case5BEntryMem246 (by decide))

theorem case5SourceBlock78RowsPart8Item3 : case5RowOk ((78,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry247 case5BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock78KeysPart8Item3 : decide (((78,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry247 case5BEntryMem247 (by decide))

theorem case5SourceBlock78RowsPart8 : case5RowsForBlock78Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part8, List.all_cons, List.all_nil, case5SourceBlock78RowsPart8Item0, case5SourceBlock78RowsPart8Item1, case5SourceBlock78RowsPart8Item2, case5SourceBlock78RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart8 :
    case5RowsForBlock78Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart8Item0 (case5BoolAndTrue case5SourceBlock78KeysPart8Item1 (case5BoolAndTrue case5SourceBlock78KeysPart8Item2 (case5BoolAndTrue case5SourceBlock78KeysPart8Item3 rfl))))

theorem case5SourceBlock78RowsPart9Item0 : case5RowOk ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock78KeysPart9Item0 : decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250 (by decide))

theorem case5SourceBlock78RowsPart9Item1 : case5RowOk ((78,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry251 case5BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock78KeysPart9Item1 : decide (((78,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry251 case5BEntryMem251 (by decide))

theorem case5SourceBlock78RowsPart9Item2 : case5RowOk ((78,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry252 case5BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock78KeysPart9Item2 : decide (((78,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry252 case5BEntryMem252 (by decide))

theorem case5SourceBlock78RowsPart9Item3 : case5RowOk ((78,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry255 case5BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock78KeysPart9Item3 : decide (((78,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry255 case5BEntryMem255 (by decide))

theorem case5SourceBlock78RowsPart9 : case5RowsForBlock78Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part9, List.all_cons, List.all_nil, case5SourceBlock78RowsPart9Item0, case5SourceBlock78RowsPart9Item1, case5SourceBlock78RowsPart9Item2, case5SourceBlock78RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart9 :
    case5RowsForBlock78Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart9Item0 (case5BoolAndTrue case5SourceBlock78KeysPart9Item1 (case5BoolAndTrue case5SourceBlock78KeysPart9Item2 (case5BoolAndTrue case5SourceBlock78KeysPart9Item3 rfl))))

private theorem case5SourceBlock78RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry260.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry264.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry266.2))) && (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry267.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry268.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry274.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry269.2)))) = true := by decide +kernel

theorem case5SourceBlock78RowsPart10Item0 : case5RowOk ((78,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry260 case5BEntryMem260
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock78KeysPart10Item0 : decide (((78,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry260 case5BEntryMem260 (by decide))

theorem case5SourceBlock78RowsPart10Item1 : case5RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock78KeysPart10Item1 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock78RowsPart10Item2 : case5RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock78KeysPart10Item2 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock78RowsPart10Item3 : case5RowOk ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock78KeysPart10Item3 : decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock78RowsPart10 : case5RowsForBlock78Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part10, List.all_cons, List.all_nil, case5SourceBlock78RowsPart10Item0, case5SourceBlock78RowsPart10Item1, case5SourceBlock78RowsPart10Item2, case5SourceBlock78RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart10 :
    case5RowsForBlock78Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart10Item0 (case5BoolAndTrue case5SourceBlock78KeysPart10Item1 (case5BoolAndTrue case5SourceBlock78KeysPart10Item2 (case5BoolAndTrue case5SourceBlock78KeysPart10Item3 rfl))))

theorem case5SourceBlock78RowsPart11Item0 : case5RowOk ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock78KeysPart11Item0 : decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock78RowsPart11Item1 : case5RowOk ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock78KeysPart11Item1 : decide (((78,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock78RowsPart11Item2 : case5RowOk ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock78KeysPart11Item2 : decide (((78,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock78RowsPart11Item3 : case5RowOk ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock78KeysPart11Item3 : decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock78RowsPart11 : case5RowsForBlock78Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part11, List.all_cons, List.all_nil, case5SourceBlock78RowsPart11Item0, case5SourceBlock78RowsPart11Item1, case5SourceBlock78RowsPart11Item2, case5SourceBlock78RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart11 :
    case5RowsForBlock78Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart11Item0 (case5BoolAndTrue case5SourceBlock78KeysPart11Item1 (case5BoolAndTrue case5SourceBlock78KeysPart11Item2 (case5BoolAndTrue case5SourceBlock78KeysPart11Item3 rfl))))

private theorem case5SourceBlock78RowsPart12Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry270.2) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry275.2))) && (((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry273.2) && (sparseRow (case5LookupBlock case5BlockCache 78) case5BEntry277.2)))) = true := by decide +kernel

theorem case5SourceBlock78RowsPart12Item0 : case5RowOk ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart12Item0_batch).1).1)
theorem case5SourceBlock78KeysPart12Item0 : decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock78RowsPart12Item1 : case5RowOk ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock78KeysPart12Item1 : decide (((78,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock78RowsPart12Item2 : case5RowOk ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock78KeysPart12Item2 : decide (((78,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock78RowsPart12Item3 : case5RowOk ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock78KeysPart12Item3 : decide (((78,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock78RowsPart12 : case5RowsForBlock78Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part12, List.all_cons, List.all_nil, case5SourceBlock78RowsPart12Item0, case5SourceBlock78RowsPart12Item1, case5SourceBlock78RowsPart12Item2, case5SourceBlock78RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock78KeysPart12 :
    case5RowsForBlock78Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart12Item0 (case5BoolAndTrue case5SourceBlock78KeysPart12Item1 (case5BoolAndTrue case5SourceBlock78KeysPart12Item2 (case5BoolAndTrue case5SourceBlock78KeysPart12Item3 rfl))))

theorem case5SourceBlock78RowsPart13Item0 : case5RowOk ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock78KeysPart13Item0 : decide (((78,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock78RowsPart13Item1 : case5RowOk ((78,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock78KeysPart13Item1 : decide (((78,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock78RowsPart13Item2 : case5RowOk ((78,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((78,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock78RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock78KeysPart13Item2 : decide (((78,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((78,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock78RowsPart13 : case5RowsForBlock78Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock78Part13, List.all_cons, List.all_nil, case5SourceBlock78RowsPart13Item0, case5SourceBlock78RowsPart13Item1, case5SourceBlock78RowsPart13Item2, Bool.true_and]

theorem case5SourceBlock78KeysPart13 :
    case5RowsForBlock78Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((78,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock78KeysPart13Item0 (case5BoolAndTrue case5SourceBlock78KeysPart13Item1 (case5BoolAndTrue case5SourceBlock78KeysPart13Item2 rfl)))

theorem case5SourceBlock78Rows :
    case5RangeCheck case5ActualBlockRowsOK 78 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock78.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock78RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock78RowsPart0 p hp

theorem case5SourceBlock78Keys :
    case5RangeCheck case5ActualBlockKeysOK 78 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock78.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock78KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock78KeysPart0 p hp


theorem case5SourceBlock79Enum :
    case5RangeCheck case5RowBlockCheck 79 1 = true :=
  case5BoundedRows_check 79 (by decide +kernel)

private theorem case5SourceBlock79RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry187.2)))) = true := by decide +kernel

theorem case5SourceBlock79RowsPart0Item0 : case5RowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock79KeysPart0Item0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock79RowsPart0Item1 : case5RowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock79KeysPart0Item1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock79RowsPart0Item2 : case5RowOk ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock79KeysPart0Item2 : decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock79RowsPart0Item3 : case5RowOk ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock79KeysPart0Item3 : decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock79RowsPart0 : case5RowsForBlock79Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part0, List.all_cons, List.all_nil, case5SourceBlock79RowsPart0Item0, case5SourceBlock79RowsPart0Item1, case5SourceBlock79RowsPart0Item2, case5SourceBlock79RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart0 :
    case5RowsForBlock79Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart0Item0 (case5BoolAndTrue case5SourceBlock79KeysPart0Item1 (case5BoolAndTrue case5SourceBlock79KeysPart0Item2 (case5BoolAndTrue case5SourceBlock79KeysPart0Item3 rfl))))

theorem case5SourceBlock79RowsPart1Item0 : case5RowOk ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock79KeysPart1Item0 : decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock79RowsPart1Item1 : case5RowOk ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock79KeysPart1Item1 : decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock79RowsPart1Item2 : case5RowOk ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock79KeysPart1Item2 : decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock79RowsPart1Item3 : case5RowOk ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock79KeysPart1Item3 : decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock79RowsPart1 : case5RowsForBlock79Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part1, List.all_cons, List.all_nil, case5SourceBlock79RowsPart1Item0, case5SourceBlock79RowsPart1Item1, case5SourceBlock79RowsPart1Item2, case5SourceBlock79RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart1 :
    case5RowsForBlock79Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart1Item0 (case5BoolAndTrue case5SourceBlock79KeysPart1Item1 (case5BoolAndTrue case5SourceBlock79KeysPart1Item2 (case5BoolAndTrue case5SourceBlock79KeysPart1Item3 rfl))))

private theorem case5SourceBlock79RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry189.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry190.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry191.2))) && (((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry197.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry203.2)))) = true := by decide +kernel

theorem case5SourceBlock79RowsPart2Item0 : case5RowOk ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock79KeysPart2Item0 : decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock79RowsPart2Item1 : case5RowOk ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock79KeysPart2Item1 : decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock79RowsPart2Item2 : case5RowOk ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock79KeysPart2Item2 : decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock79RowsPart2Item3 : case5RowOk ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock79KeysPart2Item3 : decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock79RowsPart2 : case5RowsForBlock79Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part2, List.all_cons, List.all_nil, case5SourceBlock79RowsPart2Item0, case5SourceBlock79RowsPart2Item1, case5SourceBlock79RowsPart2Item2, case5SourceBlock79RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart2 :
    case5RowsForBlock79Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart2Item0 (case5BoolAndTrue case5SourceBlock79KeysPart2Item1 (case5BoolAndTrue case5SourceBlock79KeysPart2Item2 (case5BoolAndTrue case5SourceBlock79KeysPart2Item3 rfl))))

theorem case5SourceBlock79RowsPart3Item0 : case5RowOk ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock79KeysPart3Item0 : decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock79RowsPart3Item1 : case5RowOk ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock79KeysPart3Item1 : decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock79RowsPart3Item2 : case5RowOk ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock79KeysPart3Item2 : decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock79RowsPart3Item3 : case5RowOk ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock79KeysPart3Item3 : decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock79RowsPart3 : case5RowsForBlock79Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part3, List.all_cons, List.all_nil, case5SourceBlock79RowsPart3Item0, case5SourceBlock79RowsPart3Item1, case5SourceBlock79RowsPart3Item2, case5SourceBlock79RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart3 :
    case5RowsForBlock79Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart3Item0 (case5BoolAndTrue case5SourceBlock79KeysPart3Item1 (case5BoolAndTrue case5SourceBlock79KeysPart3Item2 (case5BoolAndTrue case5SourceBlock79KeysPart3Item3 rfl))))

private theorem case5SourceBlock79RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry243.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry244.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry245.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry250.2))) && (((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry267.2)))) = true := by decide +kernel

theorem case5SourceBlock79RowsPart4Item0 : case5RowOk ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock79KeysPart4Item0 : decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock79RowsPart4Item1 : case5RowOk ((79,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock79KeysPart4Item1 : decide (((79,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244 (by decide))

theorem case5SourceBlock79RowsPart4Item2 : case5RowOk ((79,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock79KeysPart4Item2 : decide (((79,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245 (by decide))

theorem case5SourceBlock79RowsPart4Item3 : case5RowOk ((79,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock79KeysPart4Item3 : decide (((79,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250 (by decide))

theorem case5SourceBlock79RowsPart4 : case5RowsForBlock79Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part4, List.all_cons, List.all_nil, case5SourceBlock79RowsPart4Item0, case5SourceBlock79RowsPart4Item1, case5SourceBlock79RowsPart4Item2, case5SourceBlock79RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart4 :
    case5RowsForBlock79Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart4Item0 (case5BoolAndTrue case5SourceBlock79KeysPart4Item1 (case5BoolAndTrue case5SourceBlock79KeysPart4Item2 (case5BoolAndTrue case5SourceBlock79KeysPart4Item3 rfl))))

theorem case5SourceBlock79RowsPart5Item0 : case5RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock79KeysPart5Item0 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock79RowsPart5Item1 : case5RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock79KeysPart5Item1 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock79RowsPart5Item2 : case5RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock79KeysPart5Item2 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock79RowsPart5Item3 : case5RowOk ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock79KeysPart5Item3 : decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock79RowsPart5 : case5RowsForBlock79Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part5, List.all_cons, List.all_nil, case5SourceBlock79RowsPart5Item0, case5SourceBlock79RowsPart5Item1, case5SourceBlock79RowsPart5Item2, case5SourceBlock79RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart5 :
    case5RowsForBlock79Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart5Item0 (case5BoolAndTrue case5SourceBlock79KeysPart5Item1 (case5BoolAndTrue case5SourceBlock79KeysPart5Item2 (case5BoolAndTrue case5SourceBlock79KeysPart5Item3 rfl))))

private theorem case5SourceBlock79RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry269.2))) && (((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry271.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry279.2)))) = true := by decide +kernel

theorem case5SourceBlock79RowsPart6Item0 : case5RowOk ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock79KeysPart6Item0 : decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock79RowsPart6Item1 : case5RowOk ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock79KeysPart6Item1 : decide (((79,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock79RowsPart6Item2 : case5RowOk ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock79KeysPart6Item2 : decide (((79,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock79RowsPart6Item3 : case5RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock79KeysPart6Item3 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock79RowsPart6 : case5RowsForBlock79Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part6, List.all_cons, List.all_nil, case5SourceBlock79RowsPart6Item0, case5SourceBlock79RowsPart6Item1, case5SourceBlock79RowsPart6Item2, case5SourceBlock79RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart6 :
    case5RowsForBlock79Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart6Item0 (case5BoolAndTrue case5SourceBlock79KeysPart6Item1 (case5BoolAndTrue case5SourceBlock79KeysPart6Item2 (case5BoolAndTrue case5SourceBlock79KeysPart6Item3 rfl))))

theorem case5SourceBlock79RowsPart7Item0 : case5RowOk ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock79KeysPart7Item0 : decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock79RowsPart7Item1 : case5RowOk ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock79KeysPart7Item1 : decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock79RowsPart7Item2 : case5RowOk ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock79KeysPart7Item2 : decide (((79,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock79RowsPart7Item3 : case5RowOk ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock79KeysPart7Item3 : decide (((79,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock79RowsPart7 : case5RowsForBlock79Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part7, List.all_cons, List.all_nil, case5SourceBlock79RowsPart7Item0, case5SourceBlock79RowsPart7Item1, case5SourceBlock79RowsPart7Item2, case5SourceBlock79RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart7 :
    case5RowsForBlock79Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart7Item0 (case5BoolAndTrue case5SourceBlock79KeysPart7Item1 (case5BoolAndTrue case5SourceBlock79KeysPart7Item2 (case5BoolAndTrue case5SourceBlock79KeysPart7Item3 rfl))))

private theorem case5SourceBlock79RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry281.2))) && (((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry273.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry277.2)) && ((sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry282.2) && (sparseRow (case5LookupBlock case5BlockCache 79) case5BEntry283.2)))) = true := by decide +kernel

theorem case5SourceBlock79RowsPart8Item0 : case5RowOk ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock79KeysPart8Item0 : decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock79RowsPart8Item1 : case5RowOk ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock79KeysPart8Item1 : decide (((79,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock79RowsPart8Item2 : case5RowOk ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock79KeysPart8Item2 : decide (((79,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock79RowsPart8Item3 : case5RowOk ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock79KeysPart8Item3 : decide (((79,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock79RowsPart8 : case5RowsForBlock79Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part8, List.all_cons, List.all_nil, case5SourceBlock79RowsPart8Item0, case5SourceBlock79RowsPart8Item1, case5SourceBlock79RowsPart8Item2, case5SourceBlock79RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart8 :
    case5RowsForBlock79Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart8Item0 (case5BoolAndTrue case5SourceBlock79KeysPart8Item1 (case5BoolAndTrue case5SourceBlock79KeysPart8Item2 (case5BoolAndTrue case5SourceBlock79KeysPart8Item3 rfl))))

theorem case5SourceBlock79RowsPart9Item0 : case5RowOk ((79,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock79KeysPart9Item0 : decide (((79,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock79RowsPart9Item1 : case5RowOk ((79,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock79KeysPart9Item1 : decide (((79,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock79RowsPart9Item2 : case5RowOk ((79,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock79KeysPart9Item2 : decide (((79,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock79RowsPart9Item3 : case5RowOk ((79,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((79,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock79RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock79KeysPart9Item3 : decide (((79,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((79,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock79RowsPart9 : case5RowsForBlock79Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock79Part9, List.all_cons, List.all_nil, case5SourceBlock79RowsPart9Item0, case5SourceBlock79RowsPart9Item1, case5SourceBlock79RowsPart9Item2, case5SourceBlock79RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock79KeysPart9 :
    case5RowsForBlock79Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((79,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock79KeysPart9Item0 (case5BoolAndTrue case5SourceBlock79KeysPart9Item1 (case5BoolAndTrue case5SourceBlock79KeysPart9Item2 (case5BoolAndTrue case5SourceBlock79KeysPart9Item3 rfl))))

theorem case5SourceBlock79Rows :
    case5RangeCheck case5ActualBlockRowsOK 79 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock79.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock79RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock79RowsPart0 p hp

theorem case5SourceBlock79Keys :
    case5RangeCheck case5ActualBlockKeysOK 79 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock79.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock79KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock79KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
