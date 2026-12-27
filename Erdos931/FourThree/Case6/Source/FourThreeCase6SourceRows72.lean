module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock72Enum :
    case6RangeCheck case6RowBlockCheck 72 1 = true :=
  case6BoundedRows_check 72 (by decide +kernel)

private theorem case6SourceBlock72RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry178.2))) && (((sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 72) case6BEntry184.2)))) = true := by decide +kernel

theorem case6SourceBlock72RowsPart0Item0 : case6RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock72KeysPart0Item0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock72RowsPart0Item1 : case6RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock72KeysPart0Item1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock72RowsPart0Item2 : case6RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock72KeysPart0Item2 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock72RowsPart0Item3 : case6RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock72KeysPart0Item3 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock72RowsPart0 : case6RowsForBlock72Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock72Part0, List.all_cons, List.all_nil, case6SourceBlock72RowsPart0Item0, case6SourceBlock72RowsPart0Item1, case6SourceBlock72RowsPart0Item2, case6SourceBlock72RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock72KeysPart0 :
    case6RowsForBlock72Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock72KeysPart0Item0 (case6BoolAndTrue case6SourceBlock72KeysPart0Item1 (case6BoolAndTrue case6SourceBlock72KeysPart0Item2 (case6BoolAndTrue case6SourceBlock72KeysPart0Item3 rfl))))

theorem case6SourceBlock72RowsPart1Item0 : case6RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock72KeysPart1Item0 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock72RowsPart1Item1 : case6RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock72KeysPart1Item1 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock72RowsPart1Item2 : case6RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock72KeysPart1Item2 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock72RowsPart1Item3 : case6RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock72RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock72KeysPart1Item3 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock72RowsPart1 : case6RowsForBlock72Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock72Part1, List.all_cons, List.all_nil, case6SourceBlock72RowsPart1Item0, case6SourceBlock72RowsPart1Item1, case6SourceBlock72RowsPart1Item2, case6SourceBlock72RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock72KeysPart1 :
    case6RowsForBlock72Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock72KeysPart1Item0 (case6BoolAndTrue case6SourceBlock72KeysPart1Item1 (case6BoolAndTrue case6SourceBlock72KeysPart1Item2 (case6BoolAndTrue case6SourceBlock72KeysPart1Item3 rfl))))

theorem case6SourceBlock72Rows :
    case6RangeCheck case6ActualBlockRowsOK 72 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock72.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock72 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock72RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock72RowsPart0 p hp

theorem case6SourceBlock72Keys :
    case6RangeCheck case6ActualBlockKeysOK 72 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock72.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock72 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock72KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock72KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock73Enum :
    case6RangeCheck case6RowBlockCheck 73 1 = true :=
  case6BoundedRows_check 73 (by decide +kernel)

private theorem case6SourceBlock73RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry180.2))) && (((sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry183.2)) && ((sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry185.2)))) = true := by decide +kernel

theorem case6SourceBlock73RowsPart0Item0 : case6RowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock73KeysPart0Item0 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock73RowsPart0Item1 : case6RowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock73KeysPart0Item1 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock73RowsPart0Item2 : case6RowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock73KeysPart0Item2 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock73RowsPart0Item3 : case6RowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock73KeysPart0Item3 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock73RowsPart0 : case6RowsForBlock73Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock73Part0, List.all_cons, List.all_nil, case6SourceBlock73RowsPart0Item0, case6SourceBlock73RowsPart0Item1, case6SourceBlock73RowsPart0Item2, case6SourceBlock73RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock73KeysPart0 :
    case6RowsForBlock73Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock73KeysPart0Item0 (case6BoolAndTrue case6SourceBlock73KeysPart0Item1 (case6BoolAndTrue case6SourceBlock73KeysPart0Item2 (case6BoolAndTrue case6SourceBlock73KeysPart0Item3 rfl))))

theorem case6SourceBlock73RowsPart1Item0 : case6RowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock73KeysPart1Item0 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock73RowsPart1Item1 : case6RowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock73KeysPart1Item1 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock73RowsPart1Item2 : case6RowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock73KeysPart1Item2 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock73RowsPart1Item3 : case6RowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock73RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock73KeysPart1Item3 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock73RowsPart1 : case6RowsForBlock73Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock73Part1, List.all_cons, List.all_nil, case6SourceBlock73RowsPart1Item0, case6SourceBlock73RowsPart1Item1, case6SourceBlock73RowsPart1Item2, case6SourceBlock73RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock73KeysPart1 :
    case6RowsForBlock73Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock73KeysPart1Item0 (case6BoolAndTrue case6SourceBlock73KeysPart1Item1 (case6BoolAndTrue case6SourceBlock73KeysPart1Item2 (case6BoolAndTrue case6SourceBlock73KeysPart1Item3 rfl))))

private theorem case6SourceBlock73RowsPart2Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 73) case6BEntry193.2)) = true := by decide +kernel

theorem case6SourceBlock73RowsPart2Item0 : case6RowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock73RowsPart2Item0_batch).1)
theorem case6SourceBlock73KeysPart2Item0 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock73RowsPart2Item1 : case6RowOk ((73,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((73,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock73RowsPart2Item0_batch).2)
theorem case6SourceBlock73KeysPart2Item1 : decide (((73,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((73,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock73RowsPart2 : case6RowsForBlock73Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock73Part2, List.all_cons, List.all_nil, case6SourceBlock73RowsPart2Item0, case6SourceBlock73RowsPart2Item1, Bool.true_and]

theorem case6SourceBlock73KeysPart2 :
    case6RowsForBlock73Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((73,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock73KeysPart2Item0 (case6BoolAndTrue case6SourceBlock73KeysPart2Item1 rfl))

theorem case6SourceBlock73Rows :
    case6RangeCheck case6ActualBlockRowsOK 73 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock73.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock73 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock73RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock73RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock73RowsPart0 p hp

theorem case6SourceBlock73Keys :
    case6RangeCheck case6ActualBlockKeysOK 73 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock73.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock73 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock73KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock73KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock73KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock74Enum :
    case6RangeCheck case6RowBlockCheck 74 1 = true :=
  case6BoundedRows_check 74 (by decide +kernel)

private theorem case6SourceBlock74RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry180.2))) && (((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry182.2)) && ((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry184.2)))) = true := by decide +kernel

theorem case6SourceBlock74RowsPart0Item0 : case6RowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock74KeysPart0Item0 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock74RowsPart0Item1 : case6RowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock74KeysPart0Item1 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock74RowsPart0Item2 : case6RowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock74KeysPart0Item2 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock74RowsPart0Item3 : case6RowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock74KeysPart0Item3 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock74RowsPart0 : case6RowsForBlock74Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock74Part0, List.all_cons, List.all_nil, case6SourceBlock74RowsPart0Item0, case6SourceBlock74RowsPart0Item1, case6SourceBlock74RowsPart0Item2, case6SourceBlock74RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock74KeysPart0 :
    case6RowsForBlock74Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock74KeysPart0Item0 (case6BoolAndTrue case6SourceBlock74KeysPart0Item1 (case6BoolAndTrue case6SourceBlock74KeysPart0Item2 (case6BoolAndTrue case6SourceBlock74KeysPart0Item3 rfl))))

theorem case6SourceBlock74RowsPart1Item0 : case6RowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock74KeysPart1Item0 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock74RowsPart1Item1 : case6RowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock74KeysPart1Item1 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock74RowsPart1Item2 : case6RowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock74KeysPart1Item2 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock74RowsPart1Item3 : case6RowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock74KeysPart1Item3 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock74RowsPart1 : case6RowsForBlock74Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock74Part1, List.all_cons, List.all_nil, case6SourceBlock74RowsPart1Item0, case6SourceBlock74RowsPart1Item1, case6SourceBlock74RowsPart1Item2, case6SourceBlock74RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock74KeysPart1 :
    case6RowsForBlock74Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock74KeysPart1Item0 (case6BoolAndTrue case6SourceBlock74KeysPart1Item1 (case6BoolAndTrue case6SourceBlock74KeysPart1Item2 (case6BoolAndTrue case6SourceBlock74KeysPart1Item3 rfl))))

private theorem case6SourceBlock74RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry186.2)) && ((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry188.2))) && (((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry199.2)) && ((sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry200.2) && (sparseRow (case6LookupBlock case6BlockCache 74) case6BEntry201.2)))) = true := by decide +kernel

theorem case6SourceBlock74RowsPart2Item0 : case6RowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock74KeysPart2Item0 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock74RowsPart2Item1 : case6RowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock74KeysPart2Item1 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock74RowsPart2Item2 : case6RowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock74KeysPart2Item2 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock74RowsPart2Item3 : case6RowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock74KeysPart2Item3 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock74RowsPart2 : case6RowsForBlock74Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock74Part2, List.all_cons, List.all_nil, case6SourceBlock74RowsPart2Item0, case6SourceBlock74RowsPart2Item1, case6SourceBlock74RowsPart2Item2, case6SourceBlock74RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock74KeysPart2 :
    case6RowsForBlock74Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock74KeysPart2Item0 (case6BoolAndTrue case6SourceBlock74KeysPart2Item1 (case6BoolAndTrue case6SourceBlock74KeysPart2Item2 (case6BoolAndTrue case6SourceBlock74KeysPart2Item3 rfl))))

theorem case6SourceBlock74RowsPart3Item0 : case6RowOk ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock74KeysPart3Item0 : decide (((74,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock74RowsPart3Item1 : case6RowOk ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock74KeysPart3Item1 : decide (((74,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock74RowsPart3Item2 : case6RowOk ((74,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock74KeysPart3Item2 : decide (((74,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock74RowsPart3Item3 : case6RowOk ((74,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((74,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock74RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock74KeysPart3Item3 : decide (((74,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((74,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock74RowsPart3 : case6RowsForBlock74Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock74Part3, List.all_cons, List.all_nil, case6SourceBlock74RowsPart3Item0, case6SourceBlock74RowsPart3Item1, case6SourceBlock74RowsPart3Item2, case6SourceBlock74RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock74KeysPart3 :
    case6RowsForBlock74Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((74,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock74KeysPart3Item0 (case6BoolAndTrue case6SourceBlock74KeysPart3Item1 (case6BoolAndTrue case6SourceBlock74KeysPart3Item2 (case6BoolAndTrue case6SourceBlock74KeysPart3Item3 rfl))))

theorem case6SourceBlock74Rows :
    case6RangeCheck case6ActualBlockRowsOK 74 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock74.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock74 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock74RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock74RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock74RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock74RowsPart0 p hp

theorem case6SourceBlock74Keys :
    case6RangeCheck case6ActualBlockKeysOK 74 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock74.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock74 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock74KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock74KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock74KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock74KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock75Enum :
    case6RangeCheck case6RowBlockCheck 75 1 = true :=
  case6BoundedRows_check 75 (by decide +kernel)

private theorem case6SourceBlock75RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry128.2)) && ((sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry129.2) && (sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry130.2)))) = true := by decide +kernel

theorem case6SourceBlock75RowsPart0Item0 : case6RowOk ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock75KeysPart0Item0 : decide (((75,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock75RowsPart0Item1 : case6RowOk ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock75KeysPart0Item1 : decide (((75,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock75RowsPart0Item2 : case6RowOk ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock75KeysPart0Item2 : decide (((75,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock75RowsPart0Item3 : case6RowOk ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock75KeysPart0Item3 : decide (((75,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock75RowsPart0 : case6RowsForBlock75Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock75Part0, List.all_cons, List.all_nil, case6SourceBlock75RowsPart0Item0, case6SourceBlock75RowsPart0Item1, case6SourceBlock75RowsPart0Item2, case6SourceBlock75RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock75KeysPart0 :
    case6RowsForBlock75Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock75KeysPart0Item0 (case6BoolAndTrue case6SourceBlock75KeysPart0Item1 (case6BoolAndTrue case6SourceBlock75KeysPart0Item2 (case6BoolAndTrue case6SourceBlock75KeysPart0Item3 rfl))))

theorem case6SourceBlock75RowsPart1Item0 : case6RowOk ((75,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock75KeysPart1Item0 : decide (((75,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock75RowsPart1Item1 : case6RowOk ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock75KeysPart1Item1 : decide (((75,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock75RowsPart1Item2 : case6RowOk ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock75KeysPart1Item2 : decide (((75,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock75RowsPart1Item3 : case6RowOk ((75,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock75KeysPart1Item3 : decide (((75,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock75RowsPart1 : case6RowsForBlock75Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock75Part1, List.all_cons, List.all_nil, case6SourceBlock75RowsPart1Item0, case6SourceBlock75RowsPart1Item1, case6SourceBlock75RowsPart1Item2, case6SourceBlock75RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock75KeysPart1 :
    case6RowsForBlock75Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock75KeysPart1Item0 (case6BoolAndTrue case6SourceBlock75KeysPart1Item1 (case6BoolAndTrue case6SourceBlock75KeysPart1Item2 (case6BoolAndTrue case6SourceBlock75KeysPart1Item3 rfl))))

private theorem case6SourceBlock75RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry148.2)) && ((sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry149.2) && (sparseRow (case6LookupBlock case6BlockCache 75) case6BEntry177.2))) = true := by decide +kernel

theorem case6SourceBlock75RowsPart2Item0 : case6RowOk ((75,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart2Item0_batch).1).1)
theorem case6SourceBlock75KeysPart2Item0 : decide (((75,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock75RowsPart2Item1 : case6RowOk ((75,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart2Item0_batch).1).2)
theorem case6SourceBlock75KeysPart2Item1 : decide (((75,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock75RowsPart2Item2 : case6RowOk ((75,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart2Item0_batch).2).1)
theorem case6SourceBlock75KeysPart2Item2 : decide (((75,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock75RowsPart2Item3 : case6RowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock75RowsPart2Item0_batch).2).2)
theorem case6SourceBlock75KeysPart2Item3 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock75RowsPart2 : case6RowsForBlock75Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock75Part2, List.all_cons, List.all_nil, case6SourceBlock75RowsPart2Item0, case6SourceBlock75RowsPart2Item1, case6SourceBlock75RowsPart2Item2, case6SourceBlock75RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock75KeysPart2 :
    case6RowsForBlock75Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock75KeysPart2Item0 (case6BoolAndTrue case6SourceBlock75KeysPart2Item1 (case6BoolAndTrue case6SourceBlock75KeysPart2Item2 (case6BoolAndTrue case6SourceBlock75KeysPart2Item3 rfl))))

theorem case6SourceBlock75Rows :
    case6RangeCheck case6ActualBlockRowsOK 75 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock75.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock75 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock75RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock75RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock75RowsPart0 p hp

theorem case6SourceBlock75Keys :
    case6RangeCheck case6ActualBlockKeysOK 75 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock75.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock75 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock75KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock75KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock75KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock76Enum :
    case6RangeCheck case6RowBlockCheck 76 1 = true :=
  case6BoundedRows_check 76 (by decide +kernel)

private theorem case6SourceBlock76RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 76) case6BEntry118.2) && ((sparseRow (case6LookupBlock case6BlockCache 76) case6BEntry119.2) && (sparseRow (case6LookupBlock case6BlockCache 76) case6BEntry120.2))) && ((sparseRow (case6LookupBlock case6BlockCache 76) case6BEntry128.2) && ((sparseRow (case6LookupBlock case6BlockCache 76) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 76) case6BEntry178.2)))) = true := by decide +kernel

theorem case6SourceBlock76RowsPart0Item0 : case6RowOk ((76,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((76,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock76RowsPart0Item0_batch).1).1)
theorem case6SourceBlock76KeysPart0Item0 : decide (((76,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((76,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock76RowsPart0Item1 : case6RowOk ((76,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((76,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock76RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock76KeysPart0Item1 : decide (((76,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((76,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock76RowsPart0Item2 : case6RowOk ((76,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((76,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock76RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock76KeysPart0Item2 : decide (((76,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((76,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock76RowsPart0Item3 : case6RowOk ((76,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((76,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock76RowsPart0Item0_batch).2).1)
theorem case6SourceBlock76KeysPart0Item3 : decide (((76,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((76,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock76RowsPart0 : case6RowsForBlock76Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock76Part0, List.all_cons, List.all_nil, case6SourceBlock76RowsPart0Item0, case6SourceBlock76RowsPart0Item1, case6SourceBlock76RowsPart0Item2, case6SourceBlock76RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock76KeysPart0 :
    case6RowsForBlock76Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((76,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((76,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((76,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock76KeysPart0Item0 (case6BoolAndTrue case6SourceBlock76KeysPart0Item1 (case6BoolAndTrue case6SourceBlock76KeysPart0Item2 (case6BoolAndTrue case6SourceBlock76KeysPart0Item3 rfl))))

theorem case6SourceBlock76RowsPart1Item0 : case6RowOk ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock76RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock76KeysPart1Item0 : decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock76RowsPart1Item1 : case6RowOk ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock76RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock76KeysPart1Item1 : decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock76RowsPart1 : case6RowsForBlock76Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock76Part1, List.all_cons, List.all_nil, case6SourceBlock76RowsPart1Item0, case6SourceBlock76RowsPart1Item1, Bool.true_and]

theorem case6SourceBlock76KeysPart1 :
    case6RowsForBlock76Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock76KeysPart1Item0 (case6BoolAndTrue case6SourceBlock76KeysPart1Item1 rfl))

theorem case6SourceBlock76Rows :
    case6RangeCheck case6ActualBlockRowsOK 76 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock76.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock76 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock76RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock76RowsPart0 p hp

theorem case6SourceBlock76Keys :
    case6RangeCheck case6ActualBlockKeysOK 76 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock76.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock76 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock76KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock76KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock77Enum :
    case6RangeCheck case6RowBlockCheck 77 1 = true :=
  case6BoundedRows_check 77 (by decide +kernel)

private theorem case6SourceBlock77RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 77) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 77) case6BEntry177.2)) && ((sparseRow (case6LookupBlock case6BlockCache 77) case6BEntry178.2) && ((sparseRow (case6LookupBlock case6BlockCache 77) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 77) case6BEntry183.2)))) = true := by decide +kernel

theorem case6SourceBlock77RowsPart0Item0 : case6RowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock77RowsPart0Item0_batch).1).1)
theorem case6SourceBlock77KeysPart0Item0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock77RowsPart0Item1 : case6RowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock77RowsPart0Item0_batch).1).2)
theorem case6SourceBlock77KeysPart0Item1 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock77RowsPart0Item2 : case6RowOk ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock77RowsPart0Item0_batch).2).1)
theorem case6SourceBlock77KeysPart0Item2 : decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock77RowsPart0Item3 : case6RowOk ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock77RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock77KeysPart0Item3 : decide (((77,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock77RowsPart0 : case6RowsForBlock77Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock77Part0, List.all_cons, List.all_nil, case6SourceBlock77RowsPart0Item0, case6SourceBlock77RowsPart0Item1, case6SourceBlock77RowsPart0Item2, case6SourceBlock77RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock77KeysPart0 :
    case6RowsForBlock77Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock77KeysPart0Item0 (case6BoolAndTrue case6SourceBlock77KeysPart0Item1 (case6BoolAndTrue case6SourceBlock77KeysPart0Item2 (case6BoolAndTrue case6SourceBlock77KeysPart0Item3 rfl))))

theorem case6SourceBlock77RowsPart1Item0 : case6RowOk ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock77RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock77KeysPart1Item0 : decide (((77,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock77RowsPart1 : case6RowsForBlock77Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock77Part1, List.all_cons, List.all_nil, case6SourceBlock77RowsPart1Item0, Bool.true_and]

theorem case6SourceBlock77KeysPart1 :
    case6RowsForBlock77Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock77KeysPart1Item0 rfl)

theorem case6SourceBlock77Rows :
    case6RangeCheck case6ActualBlockRowsOK 77 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock77.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock77 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock77RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock77RowsPart0 p hp

theorem case6SourceBlock77Keys :
    case6RangeCheck case6ActualBlockKeysOK 77 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock77.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock77 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock77KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock77KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
