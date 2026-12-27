module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock54Enum :
    case6RangeCheck case6RowBlockCheck 54 1 = true :=
  case6BoundedRows_check 54 (by decide +kernel)

private theorem case6SourceBlock54RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry178.2))) && (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry182.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart0Item0 : case6RowOk ((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock54KeysPart0Item0 : decide (((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock54RowsPart0Item1 : case6RowOk ((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock54KeysPart0Item1 : decide (((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock54RowsPart0Item2 : case6RowOk ((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock54KeysPart0Item2 : decide (((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock54RowsPart0Item3 : case6RowOk ((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock54KeysPart0Item3 : decide (((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock54RowsPart0 : case6RowsForBlock54Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part0, List.all_cons, List.all_nil, case6SourceBlock54RowsPart0Item0, case6SourceBlock54RowsPart0Item1, case6SourceBlock54RowsPart0Item2, case6SourceBlock54RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart0 :
    case6RowsForBlock54Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart0Item0 (case6BoolAndTrue case6SourceBlock54KeysPart0Item1 (case6BoolAndTrue case6SourceBlock54KeysPart0Item2 (case6BoolAndTrue case6SourceBlock54KeysPart0Item3 rfl))))

theorem case6SourceBlock54RowsPart1Item0 : case6RowOk ((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock54KeysPart1Item0 : decide (((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock54RowsPart1Item1 : case6RowOk ((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock54KeysPart1Item1 : decide (((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock54RowsPart1Item2 : case6RowOk ((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart1Item2 : decide (((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock54RowsPart1Item3 : case6RowOk ((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart1Item3 : decide (((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock54RowsPart1 : case6RowsForBlock54Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part1, List.all_cons, List.all_nil, case6SourceBlock54RowsPart1Item0, case6SourceBlock54RowsPart1Item1, case6SourceBlock54RowsPart1Item2, case6SourceBlock54RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart1 :
    case6RowsForBlock54Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart1Item0 (case6BoolAndTrue case6SourceBlock54KeysPart1Item1 (case6BoolAndTrue case6SourceBlock54KeysPart1Item2 (case6BoolAndTrue case6SourceBlock54KeysPart1Item3 rfl))))

private theorem case6SourceBlock54RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry195.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry203.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry216.2))) && (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry184.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry186.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart2Item0 : case6RowOk ((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock54KeysPart2Item0 : decide (((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock54RowsPart2Item1 : case6RowOk ((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock54KeysPart2Item1 : decide (((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock54RowsPart2Item2 : case6RowOk ((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock54KeysPart2Item2 : decide (((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203 (by decide))

theorem case6SourceBlock54RowsPart2Item3 : case6RowOk ((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry216 case6BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock54KeysPart2Item3 : decide (((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry216 case6BEntryMem216 (by decide))

theorem case6SourceBlock54RowsPart2 : case6RowsForBlock54Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part2, List.all_cons, List.all_nil, case6SourceBlock54RowsPart2Item0, case6SourceBlock54RowsPart2Item1, case6SourceBlock54RowsPart2Item2, case6SourceBlock54RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart2 :
    case6RowsForBlock54Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart2Item0 (case6BoolAndTrue case6SourceBlock54KeysPart2Item1 (case6BoolAndTrue case6SourceBlock54KeysPart2Item2 (case6BoolAndTrue case6SourceBlock54KeysPart2Item3 rfl))))

theorem case6SourceBlock54RowsPart3Item0 : case6RowOk ((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock54KeysPart3Item0 : decide (((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock54RowsPart3Item1 : case6RowOk ((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock54KeysPart3Item1 : decide (((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock54RowsPart3Item2 : case6RowOk ((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart3Item2 : decide (((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock54RowsPart3Item3 : case6RowOk ((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart3Item3 : decide (((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock54RowsPart3 : case6RowsForBlock54Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part3, List.all_cons, List.all_nil, case6SourceBlock54RowsPart3Item0, case6SourceBlock54RowsPart3Item1, case6SourceBlock54RowsPart3Item2, case6SourceBlock54RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart3 :
    case6RowsForBlock54Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart3Item0 (case6BoolAndTrue case6SourceBlock54KeysPart3Item1 (case6BoolAndTrue case6SourceBlock54KeysPart3Item2 (case6BoolAndTrue case6SourceBlock54KeysPart3Item3 rfl))))

private theorem case6SourceBlock54RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry190.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry196.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry204.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry217.2))) && (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry188.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry191.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry197.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart4Item0 : case6RowOk ((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock54KeysPart4Item0 : decide (((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock54RowsPart4Item1 : case6RowOk ((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock54KeysPart4Item1 : decide (((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock54RowsPart4Item2 : case6RowOk ((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock54KeysPart4Item2 : decide (((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204 (by decide))

theorem case6SourceBlock54RowsPart4Item3 : case6RowOk ((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry217 case6BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock54KeysPart4Item3 : decide (((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry217 case6BEntryMem217 (by decide))

theorem case6SourceBlock54RowsPart4 : case6RowsForBlock54Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part4, List.all_cons, List.all_nil, case6SourceBlock54RowsPart4Item0, case6SourceBlock54RowsPart4Item1, case6SourceBlock54RowsPart4Item2, case6SourceBlock54RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart4 :
    case6RowsForBlock54Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart4Item0 (case6BoolAndTrue case6SourceBlock54KeysPart4Item1 (case6BoolAndTrue case6SourceBlock54KeysPart4Item2 (case6BoolAndTrue case6SourceBlock54KeysPart4Item3 rfl))))

theorem case6SourceBlock54RowsPart5Item0 : case6RowOk ((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock54KeysPart5Item0 : decide (((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock54RowsPart5Item1 : case6RowOk ((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock54KeysPart5Item1 : decide (((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock54RowsPart5Item2 : case6RowOk ((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart5Item2 : decide (((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock54RowsPart5Item3 : case6RowOk ((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart5Item3 : decide (((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock54RowsPart5 : case6RowsForBlock54Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part5, List.all_cons, List.all_nil, case6SourceBlock54RowsPart5Item0, case6SourceBlock54RowsPart5Item1, case6SourceBlock54RowsPart5Item2, case6SourceBlock54RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart5 :
    case6RowsForBlock54Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart5Item0 (case6BoolAndTrue case6SourceBlock54KeysPart5Item1 (case6BoolAndTrue case6SourceBlock54KeysPart5Item2 (case6BoolAndTrue case6SourceBlock54KeysPart5Item3 rfl))))

private theorem case6SourceBlock54RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry205.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry218.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry192.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry198.2))) && (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry206.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry219.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry207.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry220.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart6Item0 : case6RowOk ((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock54KeysPart6Item0 : decide (((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205 (by decide))

theorem case6SourceBlock54RowsPart6Item1 : case6RowOk ((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry218 case6BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock54KeysPart6Item1 : decide (((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry218 case6BEntryMem218 (by decide))

theorem case6SourceBlock54RowsPart6Item2 : case6RowOk ((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock54KeysPart6Item2 : decide (((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock54RowsPart6Item3 : case6RowOk ((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock54KeysPart6Item3 : decide (((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock54RowsPart6 : case6RowsForBlock54Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part6, List.all_cons, List.all_nil, case6SourceBlock54RowsPart6Item0, case6SourceBlock54RowsPart6Item1, case6SourceBlock54RowsPart6Item2, case6SourceBlock54RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart6 :
    case6RowsForBlock54Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart6Item0 (case6BoolAndTrue case6SourceBlock54KeysPart6Item1 (case6BoolAndTrue case6SourceBlock54KeysPart6Item2 (case6BoolAndTrue case6SourceBlock54KeysPart6Item3 rfl))))

theorem case6SourceBlock54RowsPart7Item0 : case6RowOk ((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock54KeysPart7Item0 : decide (((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206 (by decide))

theorem case6SourceBlock54RowsPart7Item1 : case6RowOk ((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry219 case6BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock54KeysPart7Item1 : decide (((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry219 case6BEntryMem219 (by decide))

theorem case6SourceBlock54RowsPart7Item2 : case6RowOk ((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart7Item2 : decide (((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207 (by decide))

theorem case6SourceBlock54RowsPart7Item3 : case6RowOk ((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry220 case6BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart7Item3 : decide (((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry220 case6BEntryMem220 (by decide))

theorem case6SourceBlock54RowsPart7 : case6RowsForBlock54Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part7, List.all_cons, List.all_nil, case6SourceBlock54RowsPart7Item0, case6SourceBlock54RowsPart7Item1, case6SourceBlock54RowsPart7Item2, case6SourceBlock54RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart7 :
    case6RowsForBlock54Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart7Item0 (case6BoolAndTrue case6SourceBlock54KeysPart7Item1 (case6BoolAndTrue case6SourceBlock54KeysPart7Item2 (case6BoolAndTrue case6SourceBlock54KeysPart7Item3 rfl))))

private theorem case6SourceBlock54RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry199.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry200.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry208.2))) && (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry209.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry221.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry222.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry201.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart8Item0 : case6RowOk ((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock54KeysPart8Item0 : decide (((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock54RowsPart8Item1 : case6RowOk ((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock54KeysPart8Item1 : decide (((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock54RowsPart8Item2 : case6RowOk ((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock54KeysPart8Item2 : decide (((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock54RowsPart8Item3 : case6RowOk ((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock54KeysPart8Item3 : decide (((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock54RowsPart8 : case6RowsForBlock54Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part8, List.all_cons, List.all_nil, case6SourceBlock54RowsPart8Item0, case6SourceBlock54RowsPart8Item1, case6SourceBlock54RowsPart8Item2, case6SourceBlock54RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart8 :
    case6RowsForBlock54Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart8Item0 (case6BoolAndTrue case6SourceBlock54KeysPart8Item1 (case6BoolAndTrue case6SourceBlock54KeysPart8Item2 (case6BoolAndTrue case6SourceBlock54KeysPart8Item3 rfl))))

theorem case6SourceBlock54RowsPart9Item0 : case6RowOk ((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock54KeysPart9Item0 : decide (((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209 (by decide))

theorem case6SourceBlock54RowsPart9Item1 : case6RowOk ((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock54KeysPart9Item1 : decide (((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221 (by decide))

theorem case6SourceBlock54RowsPart9Item2 : case6RowOk ((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry222 case6BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart9Item2 : decide (((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry222 case6BEntryMem222 (by decide))

theorem case6SourceBlock54RowsPart9Item3 : case6RowOk ((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart9Item3 : decide (((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock54RowsPart9 : case6RowsForBlock54Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part9, List.all_cons, List.all_nil, case6SourceBlock54RowsPart9Item0, case6SourceBlock54RowsPart9Item1, case6SourceBlock54RowsPart9Item2, case6SourceBlock54RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart9 :
    case6RowsForBlock54Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart9Item0 (case6BoolAndTrue case6SourceBlock54KeysPart9Item1 (case6BoolAndTrue case6SourceBlock54KeysPart9Item2 (case6BoolAndTrue case6SourceBlock54KeysPart9Item3 rfl))))

private theorem case6SourceBlock54RowsPart10Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry210.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry211.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry223.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry224.2))) && (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry212.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry225.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry226.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry227.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart10Item0 : case6RowOk ((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).1).1).1)
theorem case6SourceBlock54KeysPart10Item0 : decide (((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock54RowsPart10Item1 : case6RowOk ((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).1).1).2)
theorem case6SourceBlock54KeysPart10Item1 : decide (((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211 (by decide))

theorem case6SourceBlock54RowsPart10Item2 : case6RowOk ((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry223 case6BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).1).2).1)
theorem case6SourceBlock54KeysPart10Item2 : decide (((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry223 case6BEntryMem223 (by decide))

theorem case6SourceBlock54RowsPart10Item3 : case6RowOk ((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry224 case6BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).1).2).2)
theorem case6SourceBlock54KeysPart10Item3 : decide (((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry224 case6BEntryMem224 (by decide))

theorem case6SourceBlock54RowsPart10 : case6RowsForBlock54Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part10, List.all_cons, List.all_nil, case6SourceBlock54RowsPart10Item0, case6SourceBlock54RowsPart10Item1, case6SourceBlock54RowsPart10Item2, case6SourceBlock54RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart10 :
    case6RowsForBlock54Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart10Item0 (case6BoolAndTrue case6SourceBlock54KeysPart10Item1 (case6BoolAndTrue case6SourceBlock54KeysPart10Item2 (case6BoolAndTrue case6SourceBlock54KeysPart10Item3 rfl))))

theorem case6SourceBlock54RowsPart11Item0 : case6RowOk ((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).2).1).1)
theorem case6SourceBlock54KeysPart11Item0 : decide (((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212 (by decide))

theorem case6SourceBlock54RowsPart11Item1 : case6RowOk ((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).2).1).2)
theorem case6SourceBlock54KeysPart11Item1 : decide (((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225 (by decide))

theorem case6SourceBlock54RowsPart11Item2 : case6RowOk ((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry226 case6BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart11Item2 : decide (((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry226 case6BEntryMem226 (by decide))

theorem case6SourceBlock54RowsPart11Item3 : case6RowOk ((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry227 case6BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart11Item3 : decide (((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry227 case6BEntryMem227 (by decide))

theorem case6SourceBlock54RowsPart11 : case6RowsForBlock54Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part11, List.all_cons, List.all_nil, case6SourceBlock54RowsPart11Item0, case6SourceBlock54RowsPart11Item1, case6SourceBlock54RowsPart11Item2, case6SourceBlock54RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart11 :
    case6RowsForBlock54Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart11Item0 (case6BoolAndTrue case6SourceBlock54KeysPart11Item1 (case6BoolAndTrue case6SourceBlock54KeysPart11Item2 (case6BoolAndTrue case6SourceBlock54KeysPart11Item3 rfl))))

private theorem case6SourceBlock54RowsPart12Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry213.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry228.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry229.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry230.2))) && (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry231.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry232.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry233.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry194.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart12Item0 : case6RowOk ((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).1).1).1)
theorem case6SourceBlock54KeysPart12Item0 : decide (((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213 (by decide))

theorem case6SourceBlock54RowsPart12Item1 : case6RowOk ((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).1).1).2)
theorem case6SourceBlock54KeysPart12Item1 : decide (((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228 (by decide))

theorem case6SourceBlock54RowsPart12Item2 : case6RowOk ((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).1).2).1)
theorem case6SourceBlock54KeysPart12Item2 : decide (((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229 (by decide))

theorem case6SourceBlock54RowsPart12Item3 : case6RowOk ((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry230 case6BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).1).2).2)
theorem case6SourceBlock54KeysPart12Item3 : decide (((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry230 case6BEntryMem230 (by decide))

theorem case6SourceBlock54RowsPart12 : case6RowsForBlock54Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part12, List.all_cons, List.all_nil, case6SourceBlock54RowsPart12Item0, case6SourceBlock54RowsPart12Item1, case6SourceBlock54RowsPart12Item2, case6SourceBlock54RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart12 :
    case6RowsForBlock54Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart12Item0 (case6BoolAndTrue case6SourceBlock54KeysPart12Item1 (case6BoolAndTrue case6SourceBlock54KeysPart12Item2 (case6BoolAndTrue case6SourceBlock54KeysPart12Item3 rfl))))

theorem case6SourceBlock54RowsPart13Item0 : case6RowOk ((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).2).1).1)
theorem case6SourceBlock54KeysPart13Item0 : decide (((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231 (by decide))

theorem case6SourceBlock54RowsPart13Item1 : case6RowOk ((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry232 case6BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).2).1).2)
theorem case6SourceBlock54KeysPart13Item1 : decide (((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry232 case6BEntryMem232 (by decide))

theorem case6SourceBlock54RowsPart13Item2 : case6RowOk ((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry233 case6BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart13Item2 : decide (((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry233 case6BEntryMem233 (by decide))

theorem case6SourceBlock54RowsPart13Item3 : case6RowOk ((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart12Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart13Item3 : decide (((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock54RowsPart13 : case6RowsForBlock54Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part13, List.all_cons, List.all_nil, case6SourceBlock54RowsPart13Item0, case6SourceBlock54RowsPart13Item1, case6SourceBlock54RowsPart13Item2, case6SourceBlock54RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart13 :
    case6RowsForBlock54Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart13Item0 (case6BoolAndTrue case6SourceBlock54KeysPart13Item1 (case6BoolAndTrue case6SourceBlock54KeysPart13Item2 (case6BoolAndTrue case6SourceBlock54KeysPart13Item3 rfl))))

private theorem case6SourceBlock54RowsPart14Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry202.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry214.2)) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry234.2) && ((sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry215.2) && (sparseRow (case6LookupBlock case6BlockCache 54) case6BEntry235.2)))) = true := by decide +kernel

theorem case6SourceBlock54RowsPart14Item0 : case6RowOk ((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart14Item0_batch).1).1)
theorem case6SourceBlock54KeysPart14Item0 : decide (((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202 (by decide))

theorem case6SourceBlock54RowsPart14Item1 : case6RowOk ((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry214 case6BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart14Item0_batch).1).2)
theorem case6SourceBlock54KeysPart14Item1 : decide (((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry214 case6BEntryMem214 (by decide))

theorem case6SourceBlock54RowsPart14Item2 : case6RowOk ((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry234 case6BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart14Item0_batch).2).1)
theorem case6SourceBlock54KeysPart14Item2 : decide (((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry234 case6BEntryMem234 (by decide))

theorem case6SourceBlock54RowsPart14Item3 : case6RowOk ((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry215 case6BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart14Item0_batch).2).2).1)
theorem case6SourceBlock54KeysPart14Item3 : decide (((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry215 case6BEntryMem215 (by decide))

theorem case6SourceBlock54RowsPart14 : case6RowsForBlock54Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part14, List.all_cons, List.all_nil, case6SourceBlock54RowsPart14Item0, case6SourceBlock54RowsPart14Item1, case6SourceBlock54RowsPart14Item2, case6SourceBlock54RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart14 :
    case6RowsForBlock54Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart14Item0 (case6BoolAndTrue case6SourceBlock54KeysPart14Item1 (case6BoolAndTrue case6SourceBlock54KeysPart14Item2 (case6BoolAndTrue case6SourceBlock54KeysPart14Item3 rfl))))

theorem case6SourceBlock54RowsPart15Item0 : case6RowOk ((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry235 case6BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock54RowsPart14Item0_batch).2).2).2)
theorem case6SourceBlock54KeysPart15Item0 : decide (((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry235 case6BEntryMem235 (by decide))

theorem case6SourceBlock54RowsPart15 : case6RowsForBlock54Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part15, List.all_cons, List.all_nil, case6SourceBlock54RowsPart15Item0, Bool.true_and]

theorem case6SourceBlock54KeysPart15 :
    case6RowsForBlock54Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart15Item0 rfl)

theorem case6SourceBlock54Rows :
    case6RangeCheck case6ActualBlockRowsOK 54 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock54.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock54 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock54RowsPart0 p hp

theorem case6SourceBlock54Keys :
    case6RangeCheck case6ActualBlockKeysOK 54 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock54.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock54 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock54KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock55Enum :
    case6RangeCheck case6RowBlockCheck 55 1 = true :=
  case6BoundedRows_check 55 (by decide +kernel)

private theorem case6SourceBlock55RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry124.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry125.2)))) = true := by decide +kernel

theorem case6SourceBlock55RowsPart0Item0 : case6RowOk ((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock55KeysPart0Item0 : decide (((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock55RowsPart0Item1 : case6RowOk ((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock55KeysPart0Item1 : decide (((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock55RowsPart0Item2 : case6RowOk ((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock55KeysPart0Item2 : decide (((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock55RowsPart0Item3 : case6RowOk ((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock55KeysPart0Item3 : decide (((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock55RowsPart0 : case6RowsForBlock55Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part0, List.all_cons, List.all_nil, case6SourceBlock55RowsPart0Item0, case6SourceBlock55RowsPart0Item1, case6SourceBlock55RowsPart0Item2, case6SourceBlock55RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart0 :
    case6RowsForBlock55Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart0Item0 (case6BoolAndTrue case6SourceBlock55KeysPart0Item1 (case6BoolAndTrue case6SourceBlock55KeysPart0Item2 (case6BoolAndTrue case6SourceBlock55KeysPart0Item3 rfl))))

theorem case6SourceBlock55RowsPart1Item0 : case6RowOk ((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock55KeysPart1Item0 : decide (((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock55RowsPart1Item1 : case6RowOk ((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock55KeysPart1Item1 : decide (((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock55RowsPart1Item2 : case6RowOk ((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock55KeysPart1Item2 : decide (((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock55RowsPart1Item3 : case6RowOk ((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock55KeysPart1Item3 : decide (((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock55RowsPart1 : case6RowsForBlock55Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part1, List.all_cons, List.all_nil, case6SourceBlock55RowsPart1Item0, case6SourceBlock55RowsPart1Item1, case6SourceBlock55RowsPart1Item2, case6SourceBlock55RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart1 :
    case6RowsForBlock55Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart1Item0 (case6BoolAndTrue case6SourceBlock55KeysPart1Item1 (case6BoolAndTrue case6SourceBlock55KeysPart1Item2 (case6BoolAndTrue case6SourceBlock55KeysPart1Item3 rfl))))

private theorem case6SourceBlock55RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry126.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry128.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry129.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry130.2))) && (((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry131.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry132.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry133.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry134.2)))) = true := by decide +kernel

theorem case6SourceBlock55RowsPart2Item0 : case6RowOk ((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock55KeysPart2Item0 : decide (((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126 (by decide))

theorem case6SourceBlock55RowsPart2Item1 : case6RowOk ((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock55KeysPart2Item1 : decide (((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock55RowsPart2Item2 : case6RowOk ((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock55KeysPart2Item2 : decide (((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock55RowsPart2Item3 : case6RowOk ((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock55KeysPart2Item3 : decide (((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock55RowsPart2 : case6RowsForBlock55Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part2, List.all_cons, List.all_nil, case6SourceBlock55RowsPart2Item0, case6SourceBlock55RowsPart2Item1, case6SourceBlock55RowsPart2Item2, case6SourceBlock55RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart2 :
    case6RowsForBlock55Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart2Item0 (case6BoolAndTrue case6SourceBlock55KeysPart2Item1 (case6BoolAndTrue case6SourceBlock55KeysPart2Item2 (case6BoolAndTrue case6SourceBlock55KeysPart2Item3 rfl))))

theorem case6SourceBlock55RowsPart3Item0 : case6RowOk ((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock55KeysPart3Item0 : decide (((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock55RowsPart3Item1 : case6RowOk ((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock55KeysPart3Item1 : decide (((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock55RowsPart3Item2 : case6RowOk ((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock55KeysPart3Item2 : decide (((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock55RowsPart3Item3 : case6RowOk ((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock55KeysPart3Item3 : decide (((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134 (by decide))

theorem case6SourceBlock55RowsPart3 : case6RowsForBlock55Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part3, List.all_cons, List.all_nil, case6SourceBlock55RowsPart3Item0, case6SourceBlock55RowsPart3Item1, case6SourceBlock55RowsPart3Item2, case6SourceBlock55RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart3 :
    case6RowsForBlock55Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart3Item0 (case6BoolAndTrue case6SourceBlock55KeysPart3Item1 (case6BoolAndTrue case6SourceBlock55KeysPart3Item2 (case6BoolAndTrue case6SourceBlock55KeysPart3Item3 rfl))))

private theorem case6SourceBlock55RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry137.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry138.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry139.2))) && (((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry140.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry142.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry143.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry144.2)))) = true := by decide +kernel

theorem case6SourceBlock55RowsPart4Item0 : case6RowOk ((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock55KeysPart4Item0 : decide (((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock55RowsPart4Item1 : case6RowOk ((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock55KeysPart4Item1 : decide (((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock55RowsPart4Item2 : case6RowOk ((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock55KeysPart4Item2 : decide (((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock55RowsPart4Item3 : case6RowOk ((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock55KeysPart4Item3 : decide (((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock55RowsPart4 : case6RowsForBlock55Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part4, List.all_cons, List.all_nil, case6SourceBlock55RowsPart4Item0, case6SourceBlock55RowsPart4Item1, case6SourceBlock55RowsPart4Item2, case6SourceBlock55RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart4 :
    case6RowsForBlock55Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart4Item0 (case6BoolAndTrue case6SourceBlock55KeysPart4Item1 (case6BoolAndTrue case6SourceBlock55KeysPart4Item2 (case6BoolAndTrue case6SourceBlock55KeysPart4Item3 rfl))))

theorem case6SourceBlock55RowsPart5Item0 : case6RowOk ((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock55KeysPart5Item0 : decide (((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140 (by decide))

theorem case6SourceBlock55RowsPart5Item1 : case6RowOk ((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock55KeysPart5Item1 : decide (((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock55RowsPart5Item2 : case6RowOk ((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock55KeysPart5Item2 : decide (((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock55RowsPart5Item3 : case6RowOk ((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock55KeysPart5Item3 : decide (((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144 (by decide))

theorem case6SourceBlock55RowsPart5 : case6RowsForBlock55Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part5, List.all_cons, List.all_nil, case6SourceBlock55RowsPart5Item0, case6SourceBlock55RowsPart5Item1, case6SourceBlock55RowsPart5Item2, case6SourceBlock55RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart5 :
    case6RowsForBlock55Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart5Item0 (case6BoolAndTrue case6SourceBlock55KeysPart5Item1 (case6BoolAndTrue case6SourceBlock55KeysPart5Item2 (case6BoolAndTrue case6SourceBlock55KeysPart5Item3 rfl))))

private theorem case6SourceBlock55RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry146.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry148.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry149.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry150.2))) && (((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry151.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry152.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry153.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry155.2)))) = true := by decide +kernel

theorem case6SourceBlock55RowsPart6Item0 : case6RowOk ((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock55KeysPart6Item0 : decide (((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146 (by decide))

theorem case6SourceBlock55RowsPart6Item1 : case6RowOk ((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock55KeysPart6Item1 : decide (((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock55RowsPart6Item2 : case6RowOk ((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock55KeysPart6Item2 : decide (((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock55RowsPart6Item3 : case6RowOk ((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock55KeysPart6Item3 : decide (((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock55RowsPart6 : case6RowsForBlock55Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part6, List.all_cons, List.all_nil, case6SourceBlock55RowsPart6Item0, case6SourceBlock55RowsPart6Item1, case6SourceBlock55RowsPart6Item2, case6SourceBlock55RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart6 :
    case6RowsForBlock55Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart6Item0 (case6BoolAndTrue case6SourceBlock55KeysPart6Item1 (case6BoolAndTrue case6SourceBlock55KeysPart6Item2 (case6BoolAndTrue case6SourceBlock55KeysPart6Item3 rfl))))

theorem case6SourceBlock55RowsPart7Item0 : case6RowOk ((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock55KeysPart7Item0 : decide (((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151 (by decide))

theorem case6SourceBlock55RowsPart7Item1 : case6RowOk ((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock55KeysPart7Item1 : decide (((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152 (by decide))

theorem case6SourceBlock55RowsPart7Item2 : case6RowOk ((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock55KeysPart7Item2 : decide (((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153 (by decide))

theorem case6SourceBlock55RowsPart7Item3 : case6RowOk ((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock55KeysPart7Item3 : decide (((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock55RowsPart7 : case6RowsForBlock55Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part7, List.all_cons, List.all_nil, case6SourceBlock55RowsPart7Item0, case6SourceBlock55RowsPart7Item1, case6SourceBlock55RowsPart7Item2, case6SourceBlock55RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart7 :
    case6RowsForBlock55Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart7Item0 (case6BoolAndTrue case6SourceBlock55KeysPart7Item1 (case6BoolAndTrue case6SourceBlock55KeysPart7Item2 (case6BoolAndTrue case6SourceBlock55KeysPart7Item3 rfl))))

private theorem case6SourceBlock55RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry156.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry157.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry158.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry160.2))) && (((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry161.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry164.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry165.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry166.2)))) = true := by decide +kernel

theorem case6SourceBlock55RowsPart8Item0 : case6RowOk ((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock55KeysPart8Item0 : decide (((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156 (by decide))

theorem case6SourceBlock55RowsPart8Item1 : case6RowOk ((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock55KeysPart8Item1 : decide (((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157 (by decide))

theorem case6SourceBlock55RowsPart8Item2 : case6RowOk ((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock55KeysPart8Item2 : decide (((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158 (by decide))

theorem case6SourceBlock55RowsPart8Item3 : case6RowOk ((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock55KeysPart8Item3 : decide (((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160 (by decide))

theorem case6SourceBlock55RowsPart8 : case6RowsForBlock55Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part8, List.all_cons, List.all_nil, case6SourceBlock55RowsPart8Item0, case6SourceBlock55RowsPart8Item1, case6SourceBlock55RowsPart8Item2, case6SourceBlock55RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart8 :
    case6RowsForBlock55Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart8Item0 (case6BoolAndTrue case6SourceBlock55KeysPart8Item1 (case6BoolAndTrue case6SourceBlock55KeysPart8Item2 (case6BoolAndTrue case6SourceBlock55KeysPart8Item3 rfl))))

theorem case6SourceBlock55RowsPart9Item0 : case6RowOk ((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock55KeysPart9Item0 : decide (((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161 (by decide))

theorem case6SourceBlock55RowsPart9Item1 : case6RowOk ((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock55KeysPart9Item1 : decide (((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164 (by decide))

theorem case6SourceBlock55RowsPart9Item2 : case6RowOk ((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock55KeysPart9Item2 : decide (((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165 (by decide))

theorem case6SourceBlock55RowsPart9Item3 : case6RowOk ((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock55KeysPart9Item3 : decide (((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166 (by decide))

theorem case6SourceBlock55RowsPart9 : case6RowsForBlock55Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part9, List.all_cons, List.all_nil, case6SourceBlock55RowsPart9Item0, case6SourceBlock55RowsPart9Item1, case6SourceBlock55RowsPart9Item2, case6SourceBlock55RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart9 :
    case6RowsForBlock55Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart9Item0 (case6BoolAndTrue case6SourceBlock55KeysPart9Item1 (case6BoolAndTrue case6SourceBlock55KeysPart9Item2 (case6BoolAndTrue case6SourceBlock55KeysPart9Item3 rfl))))

private theorem case6SourceBlock55RowsPart10Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry168.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry171.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry172.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry177.2))) && (((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry179.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry180.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry181.2)))) = true := by decide +kernel

theorem case6SourceBlock55RowsPart10Item0 : case6RowOk ((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).1).1).1)
theorem case6SourceBlock55KeysPart10Item0 : decide (((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168 (by decide))

theorem case6SourceBlock55RowsPart10Item1 : case6RowOk ((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).1).1).2)
theorem case6SourceBlock55KeysPart10Item1 : decide (((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171 (by decide))

theorem case6SourceBlock55RowsPart10Item2 : case6RowOk ((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).1).2).1)
theorem case6SourceBlock55KeysPart10Item2 : decide (((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172 (by decide))

theorem case6SourceBlock55RowsPart10Item3 : case6RowOk ((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).1).2).2)
theorem case6SourceBlock55KeysPart10Item3 : decide (((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock55RowsPart10 : case6RowsForBlock55Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part10, List.all_cons, List.all_nil, case6SourceBlock55RowsPart10Item0, case6SourceBlock55RowsPart10Item1, case6SourceBlock55RowsPart10Item2, case6SourceBlock55RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart10 :
    case6RowsForBlock55Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart10Item0 (case6BoolAndTrue case6SourceBlock55KeysPart10Item1 (case6BoolAndTrue case6SourceBlock55KeysPart10Item2 (case6BoolAndTrue case6SourceBlock55KeysPart10Item3 rfl))))

theorem case6SourceBlock55RowsPart11Item0 : case6RowOk ((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).2).1).1)
theorem case6SourceBlock55KeysPart11Item0 : decide (((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock55RowsPart11Item1 : case6RowOk ((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).2).1).2)
theorem case6SourceBlock55KeysPart11Item1 : decide (((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock55RowsPart11Item2 : case6RowOk ((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock55KeysPart11Item2 : decide (((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock55RowsPart11Item3 : case6RowOk ((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock55KeysPart11Item3 : decide (((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock55RowsPart11 : case6RowsForBlock55Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part11, List.all_cons, List.all_nil, case6SourceBlock55RowsPart11Item0, case6SourceBlock55RowsPart11Item1, case6SourceBlock55RowsPart11Item2, case6SourceBlock55RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart11 :
    case6RowsForBlock55Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart11Item0 (case6BoolAndTrue case6SourceBlock55KeysPart11Item1 (case6BoolAndTrue case6SourceBlock55KeysPart11Item2 (case6BoolAndTrue case6SourceBlock55KeysPart11Item3 rfl))))

private theorem case6SourceBlock55RowsPart12Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry184.2)) && ((sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 55) case6BEntry187.2))) = true := by decide +kernel

theorem case6SourceBlock55RowsPart12Item0 : case6RowOk ((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart12Item0_batch).1).1)
theorem case6SourceBlock55KeysPart12Item0 : decide (((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock55RowsPart12Item1 : case6RowOk ((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart12Item0_batch).1).2)
theorem case6SourceBlock55KeysPart12Item1 : decide (((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock55RowsPart12Item2 : case6RowOk ((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart12Item0_batch).2).1)
theorem case6SourceBlock55KeysPart12Item2 : decide (((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock55RowsPart12Item3 : case6RowOk ((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock55RowsPart12Item0_batch).2).2)
theorem case6SourceBlock55KeysPart12Item3 : decide (((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock55RowsPart12 : case6RowsForBlock55Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part12, List.all_cons, List.all_nil, case6SourceBlock55RowsPart12Item0, case6SourceBlock55RowsPart12Item1, case6SourceBlock55RowsPart12Item2, case6SourceBlock55RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart12 :
    case6RowsForBlock55Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart12Item0 (case6BoolAndTrue case6SourceBlock55KeysPart12Item1 (case6BoolAndTrue case6SourceBlock55KeysPart12Item2 (case6BoolAndTrue case6SourceBlock55KeysPart12Item3 rfl))))

theorem case6SourceBlock55Rows :
    case6RangeCheck case6ActualBlockRowsOK 55 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock55.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock55 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock55RowsPart0 p hp

theorem case6SourceBlock55Keys :
    case6RangeCheck case6ActualBlockKeysOK 55 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock55.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock55 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock55KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock56Enum :
    case6RangeCheck case6RowBlockCheck 56 1 = true :=
  case6BoundedRows_check 56 (by decide +kernel)

private theorem case6SourceBlock56RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry124.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry128.2)))) = true := by decide +kernel

theorem case6SourceBlock56RowsPart0Item0 : case6RowOk ((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock56KeysPart0Item0 : decide (((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock56RowsPart0Item1 : case6RowOk ((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock56KeysPart0Item1 : decide (((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock56RowsPart0Item2 : case6RowOk ((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock56KeysPart0Item2 : decide (((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock56RowsPart0Item3 : case6RowOk ((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock56KeysPart0Item3 : decide (((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock56RowsPart0 : case6RowsForBlock56Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part0, List.all_cons, List.all_nil, case6SourceBlock56RowsPart0Item0, case6SourceBlock56RowsPart0Item1, case6SourceBlock56RowsPart0Item2, case6SourceBlock56RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart0 :
    case6RowsForBlock56Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart0Item0 (case6BoolAndTrue case6SourceBlock56KeysPart0Item1 (case6BoolAndTrue case6SourceBlock56KeysPart0Item2 (case6BoolAndTrue case6SourceBlock56KeysPart0Item3 rfl))))

theorem case6SourceBlock56RowsPart1Item0 : case6RowOk ((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock56KeysPart1Item0 : decide (((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock56RowsPart1Item1 : case6RowOk ((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock56KeysPart1Item1 : decide (((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock56RowsPart1Item2 : case6RowOk ((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock56KeysPart1Item2 : decide (((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock56RowsPart1Item3 : case6RowOk ((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock56KeysPart1Item3 : decide (((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock56RowsPart1 : case6RowsForBlock56Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part1, List.all_cons, List.all_nil, case6SourceBlock56RowsPart1Item0, case6SourceBlock56RowsPart1Item1, case6SourceBlock56RowsPart1Item2, case6SourceBlock56RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart1 :
    case6RowsForBlock56Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart1Item0 (case6BoolAndTrue case6SourceBlock56KeysPart1Item1 (case6BoolAndTrue case6SourceBlock56KeysPart1Item2 (case6BoolAndTrue case6SourceBlock56KeysPart1Item3 rfl))))

private theorem case6SourceBlock56RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry129.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry130.2)) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry131.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry132.2))) && (((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry137.2)) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry138.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry142.2)))) = true := by decide +kernel

theorem case6SourceBlock56RowsPart2Item0 : case6RowOk ((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock56KeysPart2Item0 : decide (((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock56RowsPart2Item1 : case6RowOk ((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock56KeysPart2Item1 : decide (((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock56RowsPart2Item2 : case6RowOk ((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock56KeysPart2Item2 : decide (((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock56RowsPart2Item3 : case6RowOk ((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock56KeysPart2Item3 : decide (((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock56RowsPart2 : case6RowsForBlock56Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part2, List.all_cons, List.all_nil, case6SourceBlock56RowsPart2Item0, case6SourceBlock56RowsPart2Item1, case6SourceBlock56RowsPart2Item2, case6SourceBlock56RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart2 :
    case6RowsForBlock56Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart2Item0 (case6BoolAndTrue case6SourceBlock56KeysPart2Item1 (case6BoolAndTrue case6SourceBlock56KeysPart2Item2 (case6BoolAndTrue case6SourceBlock56KeysPart2Item3 rfl))))

theorem case6SourceBlock56RowsPart3Item0 : case6RowOk ((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock56KeysPart3Item0 : decide (((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock56RowsPart3Item1 : case6RowOk ((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock56KeysPart3Item1 : decide (((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock56RowsPart3Item2 : case6RowOk ((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock56KeysPart3Item2 : decide (((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock56RowsPart3Item3 : case6RowOk ((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock56KeysPart3Item3 : decide (((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock56RowsPart3 : case6RowsForBlock56Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part3, List.all_cons, List.all_nil, case6SourceBlock56RowsPart3Item0, case6SourceBlock56RowsPart3Item1, case6SourceBlock56RowsPart3Item2, case6SourceBlock56RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart3 :
    case6RowsForBlock56Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart3Item0 (case6BoolAndTrue case6SourceBlock56KeysPart3Item1 (case6BoolAndTrue case6SourceBlock56KeysPart3Item2 (case6BoolAndTrue case6SourceBlock56KeysPart3Item3 rfl))))

private theorem case6SourceBlock56RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry148.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry149.2)) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry178.2))) && (((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry182.2)))) = true := by decide +kernel

theorem case6SourceBlock56RowsPart4Item0 : case6RowOk ((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock56KeysPart4Item0 : decide (((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock56RowsPart4Item1 : case6RowOk ((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock56KeysPart4Item1 : decide (((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock56RowsPart4Item2 : case6RowOk ((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock56KeysPart4Item2 : decide (((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock56RowsPart4Item3 : case6RowOk ((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock56KeysPart4Item3 : decide (((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock56RowsPart4 : case6RowsForBlock56Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part4, List.all_cons, List.all_nil, case6SourceBlock56RowsPart4Item0, case6SourceBlock56RowsPart4Item1, case6SourceBlock56RowsPart4Item2, case6SourceBlock56RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart4 :
    case6RowsForBlock56Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart4Item0 (case6BoolAndTrue case6SourceBlock56KeysPart4Item1 (case6BoolAndTrue case6SourceBlock56KeysPart4Item2 (case6BoolAndTrue case6SourceBlock56KeysPart4Item3 rfl))))

theorem case6SourceBlock56RowsPart5Item0 : case6RowOk ((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock56KeysPart5Item0 : decide (((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock56RowsPart5Item1 : case6RowOk ((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock56KeysPart5Item1 : decide (((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock56RowsPart5Item2 : case6RowOk ((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock56KeysPart5Item2 : decide (((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock56RowsPart5Item3 : case6RowOk ((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock56KeysPart5Item3 : decide (((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock56RowsPart5 : case6RowsForBlock56Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part5, List.all_cons, List.all_nil, case6SourceBlock56RowsPart5Item0, case6SourceBlock56RowsPart5Item1, case6SourceBlock56RowsPart5Item2, case6SourceBlock56RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart5 :
    case6RowsForBlock56Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart5Item0 (case6BoolAndTrue case6SourceBlock56KeysPart5Item1 (case6BoolAndTrue case6SourceBlock56KeysPart5Item2 (case6BoolAndTrue case6SourceBlock56KeysPart5Item3 rfl))))

private theorem case6SourceBlock56RowsPart6Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry183.2) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry185.2))) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry186.2) && ((sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 56) case6BEntry188.2)))) = true := by decide +kernel

theorem case6SourceBlock56RowsPart6Item0 : case6RowOk ((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart6Item0_batch).1).1)
theorem case6SourceBlock56KeysPart6Item0 : decide (((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock56RowsPart6Item1 : case6RowOk ((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock56KeysPart6Item1 : decide (((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock56RowsPart6Item2 : case6RowOk ((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock56KeysPart6Item2 : decide (((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock56RowsPart6Item3 : case6RowOk ((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart6Item0_batch).2).1)
theorem case6SourceBlock56KeysPart6Item3 : decide (((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock56RowsPart6 : case6RowsForBlock56Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part6, List.all_cons, List.all_nil, case6SourceBlock56RowsPart6Item0, case6SourceBlock56RowsPart6Item1, case6SourceBlock56RowsPart6Item2, case6SourceBlock56RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart6 :
    case6RowsForBlock56Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart6Item0 (case6BoolAndTrue case6SourceBlock56KeysPart6Item1 (case6BoolAndTrue case6SourceBlock56KeysPart6Item2 (case6BoolAndTrue case6SourceBlock56KeysPart6Item3 rfl))))

theorem case6SourceBlock56RowsPart7Item0 : case6RowOk ((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock56KeysPart7Item0 : decide (((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock56RowsPart7Item1 : case6RowOk ((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock56RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock56KeysPart7Item1 : decide (((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock56RowsPart7 : case6RowsForBlock56Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part7, List.all_cons, List.all_nil, case6SourceBlock56RowsPart7Item0, case6SourceBlock56RowsPart7Item1, Bool.true_and]

theorem case6SourceBlock56KeysPart7 :
    case6RowsForBlock56Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart7Item0 (case6BoolAndTrue case6SourceBlock56KeysPart7Item1 rfl))

theorem case6SourceBlock56Rows :
    case6RangeCheck case6ActualBlockRowsOK 56 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock56.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock56 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock56RowsPart0 p hp

theorem case6SourceBlock56Keys :
    case6RangeCheck case6ActualBlockKeysOK 56 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock56.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock56 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock56KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock57Enum :
    case6RangeCheck case6RowBlockCheck 57 1 = true :=
  case6BoundedRows_check 57 (by decide +kernel)

private theorem case6SourceBlock57RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry128.2)) && ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry129.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry130.2)))) = true := by decide +kernel

theorem case6SourceBlock57RowsPart0Item0 : case6RowOk ((57,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock57KeysPart0Item0 : decide (((57,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock57RowsPart0Item1 : case6RowOk ((57,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock57KeysPart0Item1 : decide (((57,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock57RowsPart0Item2 : case6RowOk ((57,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock57KeysPart0Item2 : decide (((57,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock57RowsPart0Item3 : case6RowOk ((57,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock57KeysPart0Item3 : decide (((57,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock57RowsPart0 : case6RowsForBlock57Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock57Part0, List.all_cons, List.all_nil, case6SourceBlock57RowsPart0Item0, case6SourceBlock57RowsPart0Item1, case6SourceBlock57RowsPart0Item2, case6SourceBlock57RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock57KeysPart0 :
    case6RowsForBlock57Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock57KeysPart0Item0 (case6BoolAndTrue case6SourceBlock57KeysPart0Item1 (case6BoolAndTrue case6SourceBlock57KeysPart0Item2 (case6BoolAndTrue case6SourceBlock57KeysPart0Item3 rfl))))

theorem case6SourceBlock57RowsPart1Item0 : case6RowOk ((57,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock57KeysPart1Item0 : decide (((57,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock57RowsPart1Item1 : case6RowOk ((57,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock57KeysPart1Item1 : decide (((57,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock57RowsPart1Item2 : case6RowOk ((57,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock57KeysPart1Item2 : decide (((57,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock57RowsPart1Item3 : case6RowOk ((57,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock57KeysPart1Item3 : decide (((57,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock57RowsPart1 : case6RowsForBlock57Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock57Part1, List.all_cons, List.all_nil, case6SourceBlock57RowsPart1Item0, case6SourceBlock57RowsPart1Item1, case6SourceBlock57RowsPart1Item2, case6SourceBlock57RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock57KeysPart1 :
    case6RowsForBlock57Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock57KeysPart1Item0 (case6BoolAndTrue case6SourceBlock57KeysPart1Item1 (case6BoolAndTrue case6SourceBlock57KeysPart1Item2 (case6BoolAndTrue case6SourceBlock57KeysPart1Item3 rfl))))

private theorem case6SourceBlock57RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry177.2)) && ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry179.2))) && (((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry180.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry181.2)) && ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry182.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry189.2)))) = true := by decide +kernel

theorem case6SourceBlock57RowsPart2Item0 : case6RowOk ((57,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock57KeysPart2Item0 : decide (((57,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock57RowsPart2Item1 : case6RowOk ((57,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock57KeysPart2Item1 : decide (((57,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock57RowsPart2Item2 : case6RowOk ((57,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock57KeysPart2Item2 : decide (((57,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock57RowsPart2Item3 : case6RowOk ((57,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock57KeysPart2Item3 : decide (((57,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock57RowsPart2 : case6RowsForBlock57Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock57Part2, List.all_cons, List.all_nil, case6SourceBlock57RowsPart2Item0, case6SourceBlock57RowsPart2Item1, case6SourceBlock57RowsPart2Item2, case6SourceBlock57RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock57KeysPart2 :
    case6RowsForBlock57Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock57KeysPart2Item0 (case6BoolAndTrue case6SourceBlock57KeysPart2Item1 (case6BoolAndTrue case6SourceBlock57KeysPart2Item2 (case6BoolAndTrue case6SourceBlock57KeysPart2Item3 rfl))))

theorem case6SourceBlock57RowsPart3Item0 : case6RowOk ((57,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock57KeysPart3Item0 : decide (((57,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock57RowsPart3Item1 : case6RowOk ((57,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock57KeysPart3Item1 : decide (((57,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock57RowsPart3Item2 : case6RowOk ((57,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock57KeysPart3Item2 : decide (((57,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock57RowsPart3Item3 : case6RowOk ((57,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock57KeysPart3Item3 : decide (((57,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock57RowsPart3 : case6RowsForBlock57Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock57Part3, List.all_cons, List.all_nil, case6SourceBlock57RowsPart3Item0, case6SourceBlock57RowsPart3Item1, case6SourceBlock57RowsPart3Item2, case6SourceBlock57RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock57KeysPart3 :
    case6RowsForBlock57Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock57KeysPart3Item0 (case6BoolAndTrue case6SourceBlock57KeysPart3Item1 (case6BoolAndTrue case6SourceBlock57KeysPart3Item2 (case6BoolAndTrue case6SourceBlock57KeysPart3Item3 rfl))))

private theorem case6SourceBlock57RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry184.2)) && ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry186.2))) && (((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry190.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry187.2)) && ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry188.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry191.2)))) = true := by decide +kernel

theorem case6SourceBlock57RowsPart4Item0 : case6RowOk ((57,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock57KeysPart4Item0 : decide (((57,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock57RowsPart4Item1 : case6RowOk ((57,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock57KeysPart4Item1 : decide (((57,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock57RowsPart4Item2 : case6RowOk ((57,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock57KeysPart4Item2 : decide (((57,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock57RowsPart4Item3 : case6RowOk ((57,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock57KeysPart4Item3 : decide (((57,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock57RowsPart4 : case6RowsForBlock57Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock57Part4, List.all_cons, List.all_nil, case6SourceBlock57RowsPart4Item0, case6SourceBlock57RowsPart4Item1, case6SourceBlock57RowsPart4Item2, case6SourceBlock57RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock57KeysPart4 :
    case6RowsForBlock57Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock57KeysPart4Item0 (case6BoolAndTrue case6SourceBlock57KeysPart4Item1 (case6BoolAndTrue case6SourceBlock57KeysPart4Item2 (case6BoolAndTrue case6SourceBlock57KeysPart4Item3 rfl))))

theorem case6SourceBlock57RowsPart5Item0 : case6RowOk ((57,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock57KeysPart5Item0 : decide (((57,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock57RowsPart5Item1 : case6RowOk ((57,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock57KeysPart5Item1 : decide (((57,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock57RowsPart5Item2 : case6RowOk ((57,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock57KeysPart5Item2 : decide (((57,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock57RowsPart5Item3 : case6RowOk ((57,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock57KeysPart5Item3 : decide (((57,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock57RowsPart5 : case6RowsForBlock57Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock57Part5, List.all_cons, List.all_nil, case6SourceBlock57RowsPart5Item0, case6SourceBlock57RowsPart5Item1, case6SourceBlock57RowsPart5Item2, case6SourceBlock57RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock57KeysPart5 :
    case6RowsForBlock57Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock57KeysPart5Item0 (case6BoolAndTrue case6SourceBlock57KeysPart5Item1 (case6BoolAndTrue case6SourceBlock57KeysPart5Item2 (case6BoolAndTrue case6SourceBlock57KeysPart5Item3 rfl))))

private theorem case6SourceBlock57RowsPart6Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry192.2) && ((sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 57) case6BEntry199.2))) = true := by decide +kernel

theorem case6SourceBlock57RowsPart6Item0 : case6RowOk ((57,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock57RowsPart6Item0_batch).1)
theorem case6SourceBlock57KeysPart6Item0 : decide (((57,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock57RowsPart6Item1 : case6RowOk ((57,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart6Item0_batch).2).1)
theorem case6SourceBlock57KeysPart6Item1 : decide (((57,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock57RowsPart6Item2 : case6RowOk ((57,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((57,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock57RowsPart6Item0_batch).2).2)
theorem case6SourceBlock57KeysPart6Item2 : decide (((57,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((57,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock57RowsPart6 : case6RowsForBlock57Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock57Part6, List.all_cons, List.all_nil, case6SourceBlock57RowsPart6Item0, case6SourceBlock57RowsPart6Item1, case6SourceBlock57RowsPart6Item2, Bool.true_and]

theorem case6SourceBlock57KeysPart6 :
    case6RowsForBlock57Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((57,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock57KeysPart6Item0 (case6BoolAndTrue case6SourceBlock57KeysPart6Item1 (case6BoolAndTrue case6SourceBlock57KeysPart6Item2 rfl)))

theorem case6SourceBlock57Rows :
    case6RangeCheck case6ActualBlockRowsOK 57 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock57.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock57 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock57RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock57RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock57RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock57RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock57RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock57RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock57RowsPart0 p hp

theorem case6SourceBlock57Keys :
    case6RangeCheck case6ActualBlockKeysOK 57 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock57.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock57 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock57KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock57KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock57KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock57KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock57KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock57KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock57KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock58Enum :
    case6RangeCheck case6RowBlockCheck 58 1 = true :=
  case6BoundedRows_check 58 (by decide +kernel)

private theorem case6SourceBlock58RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry128.2))) && (((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry180.2)))) = true := by decide +kernel

theorem case6SourceBlock58RowsPart0Item0 : case6RowOk ((58,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock58KeysPart0Item0 : decide (((58,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock58RowsPart0Item1 : case6RowOk ((58,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock58KeysPart0Item1 : decide (((58,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock58RowsPart0Item2 : case6RowOk ((58,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock58KeysPart0Item2 : decide (((58,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock58RowsPart0Item3 : case6RowOk ((58,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock58KeysPart0Item3 : decide (((58,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock58RowsPart0 : case6RowsForBlock58Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part0, List.all_cons, List.all_nil, case6SourceBlock58RowsPart0Item0, case6SourceBlock58RowsPart0Item1, case6SourceBlock58RowsPart0Item2, case6SourceBlock58RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock58KeysPart0 :
    case6RowsForBlock58Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart0Item0 (case6BoolAndTrue case6SourceBlock58KeysPart0Item1 (case6BoolAndTrue case6SourceBlock58KeysPart0Item2 (case6BoolAndTrue case6SourceBlock58KeysPart0Item3 rfl))))

theorem case6SourceBlock58RowsPart1Item0 : case6RowOk ((58,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock58KeysPart1Item0 : decide (((58,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock58RowsPart1Item1 : case6RowOk ((58,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock58KeysPart1Item1 : decide (((58,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock58RowsPart1Item2 : case6RowOk ((58,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock58KeysPart1Item2 : decide (((58,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock58RowsPart1Item3 : case6RowOk ((58,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock58KeysPart1Item3 : decide (((58,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock58RowsPart1 : case6RowsForBlock58Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part1, List.all_cons, List.all_nil, case6SourceBlock58RowsPart1Item0, case6SourceBlock58RowsPart1Item1, case6SourceBlock58RowsPart1Item2, case6SourceBlock58RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock58KeysPart1 :
    case6RowsForBlock58Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart1Item0 (case6BoolAndTrue case6SourceBlock58KeysPart1Item1 (case6BoolAndTrue case6SourceBlock58KeysPart1Item2 (case6BoolAndTrue case6SourceBlock58KeysPart1Item3 rfl))))

private theorem case6SourceBlock58RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry182.2)) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry195.2))) && (((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry184.2)) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry186.2)))) = true := by decide +kernel

theorem case6SourceBlock58RowsPart2Item0 : case6RowOk ((58,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock58KeysPart2Item0 : decide (((58,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock58RowsPart2Item1 : case6RowOk ((58,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock58KeysPart2Item1 : decide (((58,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock58RowsPart2Item2 : case6RowOk ((58,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock58KeysPart2Item2 : decide (((58,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock58RowsPart2Item3 : case6RowOk ((58,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock58KeysPart2Item3 : decide (((58,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock58RowsPart2 : case6RowsForBlock58Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part2, List.all_cons, List.all_nil, case6SourceBlock58RowsPart2Item0, case6SourceBlock58RowsPart2Item1, case6SourceBlock58RowsPart2Item2, case6SourceBlock58RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock58KeysPart2 :
    case6RowsForBlock58Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart2Item0 (case6BoolAndTrue case6SourceBlock58KeysPart2Item1 (case6BoolAndTrue case6SourceBlock58KeysPart2Item2 (case6BoolAndTrue case6SourceBlock58KeysPart2Item3 rfl))))

theorem case6SourceBlock58RowsPart3Item0 : case6RowOk ((58,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock58KeysPart3Item0 : decide (((58,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock58RowsPart3Item1 : case6RowOk ((58,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock58KeysPart3Item1 : decide (((58,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock58RowsPart3Item2 : case6RowOk ((58,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock58KeysPart3Item2 : decide (((58,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock58RowsPart3Item3 : case6RowOk ((58,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock58KeysPart3Item3 : decide (((58,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock58RowsPart3 : case6RowsForBlock58Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part3, List.all_cons, List.all_nil, case6SourceBlock58RowsPart3Item0, case6SourceBlock58RowsPart3Item1, case6SourceBlock58RowsPart3Item2, case6SourceBlock58RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock58KeysPart3 :
    case6RowsForBlock58Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart3Item0 (case6BoolAndTrue case6SourceBlock58KeysPart3Item1 (case6BoolAndTrue case6SourceBlock58KeysPart3Item2 (case6BoolAndTrue case6SourceBlock58KeysPart3Item3 rfl))))

private theorem case6SourceBlock58RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry190.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry196.2)) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry188.2))) && (((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry191.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry197.2)) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry192.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry198.2)))) = true := by decide +kernel

theorem case6SourceBlock58RowsPart4Item0 : case6RowOk ((58,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock58KeysPart4Item0 : decide (((58,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock58RowsPart4Item1 : case6RowOk ((58,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock58KeysPart4Item1 : decide (((58,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock58RowsPart4Item2 : case6RowOk ((58,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock58KeysPart4Item2 : decide (((58,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock58RowsPart4Item3 : case6RowOk ((58,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock58KeysPart4Item3 : decide (((58,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock58RowsPart4 : case6RowsForBlock58Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part4, List.all_cons, List.all_nil, case6SourceBlock58RowsPart4Item0, case6SourceBlock58RowsPart4Item1, case6SourceBlock58RowsPart4Item2, case6SourceBlock58RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock58KeysPart4 :
    case6RowsForBlock58Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart4Item0 (case6BoolAndTrue case6SourceBlock58KeysPart4Item1 (case6BoolAndTrue case6SourceBlock58KeysPart4Item2 (case6BoolAndTrue case6SourceBlock58KeysPart4Item3 rfl))))

theorem case6SourceBlock58RowsPart5Item0 : case6RowOk ((58,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock58KeysPart5Item0 : decide (((58,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock58RowsPart5Item1 : case6RowOk ((58,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock58KeysPart5Item1 : decide (((58,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock58RowsPart5Item2 : case6RowOk ((58,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock58KeysPart5Item2 : decide (((58,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock58RowsPart5Item3 : case6RowOk ((58,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock58KeysPart5Item3 : decide (((58,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock58RowsPart5 : case6RowsForBlock58Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part5, List.all_cons, List.all_nil, case6SourceBlock58RowsPart5Item0, case6SourceBlock58RowsPart5Item1, case6SourceBlock58RowsPart5Item2, case6SourceBlock58RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock58KeysPart5 :
    case6RowsForBlock58Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart5Item0 (case6BoolAndTrue case6SourceBlock58KeysPart5Item1 (case6BoolAndTrue case6SourceBlock58KeysPart5Item2 (case6BoolAndTrue case6SourceBlock58KeysPart5Item3 rfl))))

private theorem case6SourceBlock58RowsPart6Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry193.2) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry199.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry200.2))) && (((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry208.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry201.2)) && ((sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry210.2) && (sparseRow (case6LookupBlock case6BlockCache 58) case6BEntry194.2)))) = true := by decide +kernel

theorem case6SourceBlock58RowsPart6Item0 : case6RowOk ((58,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart6Item0_batch).1).1)
theorem case6SourceBlock58KeysPart6Item0 : decide (((58,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock58RowsPart6Item1 : case6RowOk ((58,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock58KeysPart6Item1 : decide (((58,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock58RowsPart6Item2 : case6RowOk ((58,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock58KeysPart6Item2 : decide (((58,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock58RowsPart6Item3 : case6RowOk ((58,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock58KeysPart6Item3 : decide (((58,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock58RowsPart6 : case6RowsForBlock58Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part6, List.all_cons, List.all_nil, case6SourceBlock58RowsPart6Item0, case6SourceBlock58RowsPart6Item1, case6SourceBlock58RowsPart6Item2, case6SourceBlock58RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock58KeysPart6 :
    case6RowsForBlock58Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart6Item0 (case6BoolAndTrue case6SourceBlock58KeysPart6Item1 (case6BoolAndTrue case6SourceBlock58KeysPart6Item2 (case6BoolAndTrue case6SourceBlock58KeysPart6Item3 rfl))))

theorem case6SourceBlock58RowsPart7Item0 : case6RowOk ((58,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock58KeysPart7Item0 : decide (((58,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock58RowsPart7Item1 : case6RowOk ((58,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock58KeysPart7Item1 : decide (((58,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock58RowsPart7Item2 : case6RowOk ((58,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((58,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock58RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock58KeysPart7Item2 : decide (((58,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((58,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock58RowsPart7 : case6RowsForBlock58Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock58Part7, List.all_cons, List.all_nil, case6SourceBlock58RowsPart7Item0, case6SourceBlock58RowsPart7Item1, case6SourceBlock58RowsPart7Item2, Bool.true_and]

theorem case6SourceBlock58KeysPart7 :
    case6RowsForBlock58Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((58,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock58KeysPart7Item0 (case6BoolAndTrue case6SourceBlock58KeysPart7Item1 (case6BoolAndTrue case6SourceBlock58KeysPart7Item2 rfl)))

theorem case6SourceBlock58Rows :
    case6RangeCheck case6ActualBlockRowsOK 58 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock58.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock58 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock58RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock58RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock58RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock58RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock58RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock58RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock58RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock58RowsPart0 p hp

theorem case6SourceBlock58Keys :
    case6RangeCheck case6ActualBlockKeysOK 58 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock58.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock58 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock58KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock58KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock58KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock58KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock58KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock58KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock58KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock58KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock59Enum :
    case6RangeCheck case6RowBlockCheck 59 1 = true :=
  case6BoundedRows_check 59 (by decide +kernel)

private theorem case6SourceBlock59RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry177.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry179.2))) && (((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry180.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry181.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry182.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry189.2)))) = true := by decide +kernel

theorem case6SourceBlock59RowsPart0Item0 : case6RowOk ((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock59KeysPart0Item0 : decide (((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock59RowsPart0Item1 : case6RowOk ((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock59KeysPart0Item1 : decide (((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock59RowsPart0Item2 : case6RowOk ((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock59KeysPart0Item2 : decide (((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock59RowsPart0Item3 : case6RowOk ((59,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock59KeysPart0Item3 : decide (((59,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock59RowsPart0 : case6RowsForBlock59Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part0, List.all_cons, List.all_nil, case6SourceBlock59RowsPart0Item0, case6SourceBlock59RowsPart0Item1, case6SourceBlock59RowsPart0Item2, case6SourceBlock59RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart0 :
    case6RowsForBlock59Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart0Item0 (case6BoolAndTrue case6SourceBlock59KeysPart0Item1 (case6BoolAndTrue case6SourceBlock59KeysPart0Item2 (case6BoolAndTrue case6SourceBlock59KeysPart0Item3 rfl))))

theorem case6SourceBlock59RowsPart1Item0 : case6RowOk ((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock59KeysPart1Item0 : decide (((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock59RowsPart1Item1 : case6RowOk ((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock59KeysPart1Item1 : decide (((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock59RowsPart1Item2 : case6RowOk ((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock59KeysPart1Item2 : decide (((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock59RowsPart1Item3 : case6RowOk ((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock59KeysPart1Item3 : decide (((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock59RowsPart1 : case6RowsForBlock59Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part1, List.all_cons, List.all_nil, case6SourceBlock59RowsPart1Item0, case6SourceBlock59RowsPart1Item1, case6SourceBlock59RowsPart1Item2, case6SourceBlock59RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart1 :
    case6RowsForBlock59Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart1Item0 (case6BoolAndTrue case6SourceBlock59KeysPart1Item1 (case6BoolAndTrue case6SourceBlock59KeysPart1Item2 (case6BoolAndTrue case6SourceBlock59KeysPart1Item3 rfl))))

private theorem case6SourceBlock59RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry195.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry203.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry184.2))) && (((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry186.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry190.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry196.2)))) = true := by decide +kernel

theorem case6SourceBlock59RowsPart2Item0 : case6RowOk ((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock59KeysPart2Item0 : decide (((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock59RowsPart2Item1 : case6RowOk ((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock59KeysPart2Item1 : decide (((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203 (by decide))

theorem case6SourceBlock59RowsPart2Item2 : case6RowOk ((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock59KeysPart2Item2 : decide (((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock59RowsPart2Item3 : case6RowOk ((59,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock59KeysPart2Item3 : decide (((59,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock59RowsPart2 : case6RowsForBlock59Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part2, List.all_cons, List.all_nil, case6SourceBlock59RowsPart2Item0, case6SourceBlock59RowsPart2Item1, case6SourceBlock59RowsPart2Item2, case6SourceBlock59RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart2 :
    case6RowsForBlock59Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart2Item0 (case6BoolAndTrue case6SourceBlock59KeysPart2Item1 (case6BoolAndTrue case6SourceBlock59KeysPart2Item2 (case6BoolAndTrue case6SourceBlock59KeysPart2Item3 rfl))))

theorem case6SourceBlock59RowsPart3Item0 : case6RowOk ((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock59KeysPart3Item0 : decide (((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock59RowsPart3Item1 : case6RowOk ((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock59KeysPart3Item1 : decide (((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock59RowsPart3Item2 : case6RowOk ((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock59KeysPart3Item2 : decide (((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock59RowsPart3Item3 : case6RowOk ((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock59KeysPart3Item3 : decide (((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock59RowsPart3 : case6RowsForBlock59Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part3, List.all_cons, List.all_nil, case6SourceBlock59RowsPart3Item0, case6SourceBlock59RowsPart3Item1, case6SourceBlock59RowsPart3Item2, case6SourceBlock59RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart3 :
    case6RowsForBlock59Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart3Item0 (case6BoolAndTrue case6SourceBlock59KeysPart3Item1 (case6BoolAndTrue case6SourceBlock59KeysPart3Item2 (case6BoolAndTrue case6SourceBlock59KeysPart3Item3 rfl))))

private theorem case6SourceBlock59RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry204.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry187.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry188.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry191.2))) && (((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry197.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry205.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry192.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry198.2)))) = true := by decide +kernel

theorem case6SourceBlock59RowsPart4Item0 : case6RowOk ((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock59KeysPart4Item0 : decide (((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204 (by decide))

theorem case6SourceBlock59RowsPart4Item1 : case6RowOk ((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock59KeysPart4Item1 : decide (((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock59RowsPart4Item2 : case6RowOk ((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock59KeysPart4Item2 : decide (((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock59RowsPart4Item3 : case6RowOk ((59,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock59KeysPart4Item3 : decide (((59,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock59RowsPart4 : case6RowsForBlock59Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part4, List.all_cons, List.all_nil, case6SourceBlock59RowsPart4Item0, case6SourceBlock59RowsPart4Item1, case6SourceBlock59RowsPart4Item2, case6SourceBlock59RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart4 :
    case6RowsForBlock59Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart4Item0 (case6BoolAndTrue case6SourceBlock59KeysPart4Item1 (case6BoolAndTrue case6SourceBlock59KeysPart4Item2 (case6BoolAndTrue case6SourceBlock59KeysPart4Item3 rfl))))

theorem case6SourceBlock59RowsPart5Item0 : case6RowOk ((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock59KeysPart5Item0 : decide (((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock59RowsPart5Item1 : case6RowOk ((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock59KeysPart5Item1 : decide (((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205 (by decide))

theorem case6SourceBlock59RowsPart5Item2 : case6RowOk ((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock59KeysPart5Item2 : decide (((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock59RowsPart5Item3 : case6RowOk ((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock59KeysPart5Item3 : decide (((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock59RowsPart5 : case6RowsForBlock59Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part5, List.all_cons, List.all_nil, case6SourceBlock59RowsPart5Item0, case6SourceBlock59RowsPart5Item1, case6SourceBlock59RowsPart5Item2, case6SourceBlock59RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart5 :
    case6RowsForBlock59Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart5Item0 (case6BoolAndTrue case6SourceBlock59KeysPart5Item1 (case6BoolAndTrue case6SourceBlock59KeysPart5Item2 (case6BoolAndTrue case6SourceBlock59KeysPart5Item3 rfl))))

private theorem case6SourceBlock59RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry206.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry207.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry199.2))) && (((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry200.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry208.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry209.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry221.2)))) = true := by decide +kernel

theorem case6SourceBlock59RowsPart6Item0 : case6RowOk ((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock59KeysPart6Item0 : decide (((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206 (by decide))

theorem case6SourceBlock59RowsPart6Item1 : case6RowOk ((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock59KeysPart6Item1 : decide (((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207 (by decide))

theorem case6SourceBlock59RowsPart6Item2 : case6RowOk ((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock59KeysPart6Item2 : decide (((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock59RowsPart6Item3 : case6RowOk ((59,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock59KeysPart6Item3 : decide (((59,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock59RowsPart6 : case6RowsForBlock59Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part6, List.all_cons, List.all_nil, case6SourceBlock59RowsPart6Item0, case6SourceBlock59RowsPart6Item1, case6SourceBlock59RowsPart6Item2, case6SourceBlock59RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart6 :
    case6RowsForBlock59Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart6Item0 (case6BoolAndTrue case6SourceBlock59KeysPart6Item1 (case6BoolAndTrue case6SourceBlock59KeysPart6Item2 (case6BoolAndTrue case6SourceBlock59KeysPart6Item3 rfl))))

theorem case6SourceBlock59RowsPart7Item0 : case6RowOk ((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock59KeysPart7Item0 : decide (((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock59RowsPart7Item1 : case6RowOk ((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock59KeysPart7Item1 : decide (((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock59RowsPart7Item2 : case6RowOk ((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock59KeysPart7Item2 : decide (((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209 (by decide))

theorem case6SourceBlock59RowsPart7Item3 : case6RowOk ((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock59KeysPart7Item3 : decide (((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221 (by decide))

theorem case6SourceBlock59RowsPart7 : case6RowsForBlock59Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part7, List.all_cons, List.all_nil, case6SourceBlock59RowsPart7Item0, case6SourceBlock59RowsPart7Item1, case6SourceBlock59RowsPart7Item2, case6SourceBlock59RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart7 :
    case6RowsForBlock59Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart7Item0 (case6BoolAndTrue case6SourceBlock59KeysPart7Item1 (case6BoolAndTrue case6SourceBlock59KeysPart7Item2 (case6BoolAndTrue case6SourceBlock59KeysPart7Item3 rfl))))

private theorem case6SourceBlock59RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry201.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry210.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry211.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry223.2))) && (((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry212.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry225.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry213.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry228.2)))) = true := by decide +kernel

theorem case6SourceBlock59RowsPart8Item0 : case6RowOk ((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock59KeysPart8Item0 : decide (((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock59RowsPart8Item1 : case6RowOk ((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock59KeysPart8Item1 : decide (((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock59RowsPart8Item2 : case6RowOk ((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock59KeysPart8Item2 : decide (((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211 (by decide))

theorem case6SourceBlock59RowsPart8Item3 : case6RowOk ((59,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry223 case6BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock59KeysPart8Item3 : decide (((59,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry223 case6BEntryMem223 (by decide))

theorem case6SourceBlock59RowsPart8 : case6RowsForBlock59Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part8, List.all_cons, List.all_nil, case6SourceBlock59RowsPart8Item0, case6SourceBlock59RowsPart8Item1, case6SourceBlock59RowsPart8Item2, case6SourceBlock59RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart8 :
    case6RowsForBlock59Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart8Item0 (case6BoolAndTrue case6SourceBlock59KeysPart8Item1 (case6BoolAndTrue case6SourceBlock59KeysPart8Item2 (case6BoolAndTrue case6SourceBlock59KeysPart8Item3 rfl))))

theorem case6SourceBlock59RowsPart9Item0 : case6RowOk ((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock59KeysPart9Item0 : decide (((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212 (by decide))

theorem case6SourceBlock59RowsPart9Item1 : case6RowOk ((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock59KeysPart9Item1 : decide (((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225 (by decide))

theorem case6SourceBlock59RowsPart9Item2 : case6RowOk ((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock59KeysPart9Item2 : decide (((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213 (by decide))

theorem case6SourceBlock59RowsPart9Item3 : case6RowOk ((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock59KeysPart9Item3 : decide (((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228 (by decide))

theorem case6SourceBlock59RowsPart9 : case6RowsForBlock59Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part9, List.all_cons, List.all_nil, case6SourceBlock59RowsPart9Item0, case6SourceBlock59RowsPart9Item1, case6SourceBlock59RowsPart9Item2, case6SourceBlock59RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart9 :
    case6RowsForBlock59Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart9Item0 (case6BoolAndTrue case6SourceBlock59KeysPart9Item1 (case6BoolAndTrue case6SourceBlock59KeysPart9Item2 (case6BoolAndTrue case6SourceBlock59KeysPart9Item3 rfl))))

private theorem case6SourceBlock59RowsPart10Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry229.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry231.2)) && ((sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry194.2) && (sparseRow (case6LookupBlock case6BlockCache 59) case6BEntry202.2))) = true := by decide +kernel

theorem case6SourceBlock59RowsPart10Item0 : case6RowOk ((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart10Item0_batch).1).1)
theorem case6SourceBlock59KeysPart10Item0 : decide (((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229 (by decide))

theorem case6SourceBlock59RowsPart10Item1 : case6RowOk ((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart10Item0_batch).1).2)
theorem case6SourceBlock59KeysPart10Item1 : decide (((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231 (by decide))

theorem case6SourceBlock59RowsPart10Item2 : case6RowOk ((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart10Item0_batch).2).1)
theorem case6SourceBlock59KeysPart10Item2 : decide (((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock59RowsPart10Item3 : case6RowOk ((59,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock59RowsPart10Item0_batch).2).2)
theorem case6SourceBlock59KeysPart10Item3 : decide (((59,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202 (by decide))

theorem case6SourceBlock59RowsPart10 : case6RowsForBlock59Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part10, List.all_cons, List.all_nil, case6SourceBlock59RowsPart10Item0, case6SourceBlock59RowsPart10Item1, case6SourceBlock59RowsPart10Item2, case6SourceBlock59RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart10 :
    case6RowsForBlock59Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart10Item0 (case6BoolAndTrue case6SourceBlock59KeysPart10Item1 (case6BoolAndTrue case6SourceBlock59KeysPart10Item2 (case6BoolAndTrue case6SourceBlock59KeysPart10Item3 rfl))))

theorem case6SourceBlock59Rows :
    case6RangeCheck case6ActualBlockRowsOK 59 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock59.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock59 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock59RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock59RowsPart0 p hp

theorem case6SourceBlock59Keys :
    case6RangeCheck case6ActualBlockKeysOK 59 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock59.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock59 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock59KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock59KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
