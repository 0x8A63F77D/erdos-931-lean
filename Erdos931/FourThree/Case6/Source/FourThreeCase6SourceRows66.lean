module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock66Enum :
    case6RangeCheck case6RowBlockCheck 66 1 = true :=
  case6BoundedRows_check 66 (by decide +kernel)

private theorem case6SourceBlock66RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry128.2)) && ((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry129.2) && (sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry130.2)))) = true := by decide +kernel

theorem case6SourceBlock66RowsPart0Item0 : case6RowOk ((66,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock66KeysPart0Item0 : decide (((66,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock66RowsPart0Item1 : case6RowOk ((66,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock66KeysPart0Item1 : decide (((66,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock66RowsPart0Item2 : case6RowOk ((66,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock66KeysPart0Item2 : decide (((66,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock66RowsPart0Item3 : case6RowOk ((66,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock66KeysPart0Item3 : decide (((66,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock66RowsPart0 : case6RowsForBlock66Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock66Part0, List.all_cons, List.all_nil, case6SourceBlock66RowsPart0Item0, case6SourceBlock66RowsPart0Item1, case6SourceBlock66RowsPart0Item2, case6SourceBlock66RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock66KeysPart0 :
    case6RowsForBlock66Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((66,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock66KeysPart0Item0 (case6BoolAndTrue case6SourceBlock66KeysPart0Item1 (case6BoolAndTrue case6SourceBlock66KeysPart0Item2 (case6BoolAndTrue case6SourceBlock66KeysPart0Item3 rfl))))

theorem case6SourceBlock66RowsPart1Item0 : case6RowOk ((66,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock66KeysPart1Item0 : decide (((66,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock66RowsPart1Item1 : case6RowOk ((66,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock66KeysPart1Item1 : decide (((66,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock66RowsPart1Item2 : case6RowOk ((66,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock66KeysPart1Item2 : decide (((66,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock66RowsPart1Item3 : case6RowOk ((66,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock66KeysPart1Item3 : decide (((66,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock66RowsPart1 : case6RowsForBlock66Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock66Part1, List.all_cons, List.all_nil, case6SourceBlock66RowsPart1Item0, case6SourceBlock66RowsPart1Item1, case6SourceBlock66RowsPart1Item2, case6SourceBlock66RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock66KeysPart1 :
    case6RowsForBlock66Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((66,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock66KeysPart1Item0 (case6BoolAndTrue case6SourceBlock66KeysPart1Item1 (case6BoolAndTrue case6SourceBlock66KeysPart1Item2 (case6BoolAndTrue case6SourceBlock66KeysPart1Item3 rfl))))

private theorem case6SourceBlock66RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry136.2) && ((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry178.2))) && (((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 66) case6BEntry184.2)))) = true := by decide +kernel

theorem case6SourceBlock66RowsPart2Item0 : case6RowOk ((66,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart2Item0_batch).1).1)
theorem case6SourceBlock66KeysPart2Item0 : decide (((66,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock66RowsPart2Item1 : case6RowOk ((66,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock66KeysPart2Item1 : decide (((66,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock66RowsPart2Item2 : case6RowOk ((66,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock66KeysPart2Item2 : decide (((66,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock66RowsPart2Item3 : case6RowOk ((66,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock66KeysPart2Item3 : decide (((66,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock66RowsPart2 : case6RowsForBlock66Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock66Part2, List.all_cons, List.all_nil, case6SourceBlock66RowsPart2Item0, case6SourceBlock66RowsPart2Item1, case6SourceBlock66RowsPart2Item2, case6SourceBlock66RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock66KeysPart2 :
    case6RowsForBlock66Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((66,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock66KeysPart2Item0 (case6BoolAndTrue case6SourceBlock66KeysPart2Item1 (case6BoolAndTrue case6SourceBlock66KeysPart2Item2 (case6BoolAndTrue case6SourceBlock66KeysPart2Item3 rfl))))

theorem case6SourceBlock66RowsPart3Item0 : case6RowOk ((66,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock66KeysPart3Item0 : decide (((66,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock66RowsPart3Item1 : case6RowOk ((66,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock66KeysPart3Item1 : decide (((66,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock66RowsPart3Item2 : case6RowOk ((66,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((66,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock66RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock66KeysPart3Item2 : decide (((66,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((66,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock66RowsPart3 : case6RowsForBlock66Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock66Part3, List.all_cons, List.all_nil, case6SourceBlock66RowsPart3Item0, case6SourceBlock66RowsPart3Item1, case6SourceBlock66RowsPart3Item2, Bool.true_and]

theorem case6SourceBlock66KeysPart3 :
    case6RowsForBlock66Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((66,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((66,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock66KeysPart3Item0 (case6BoolAndTrue case6SourceBlock66KeysPart3Item1 (case6BoolAndTrue case6SourceBlock66KeysPart3Item2 rfl)))

theorem case6SourceBlock66Rows :
    case6RangeCheck case6ActualBlockRowsOK 66 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock66.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock66 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock66RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock66RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock66RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock66RowsPart0 p hp

theorem case6SourceBlock66Keys :
    case6RangeCheck case6ActualBlockKeysOK 66 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock66.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock66 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock66KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock66KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock66KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock66KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock67Enum :
    case6RangeCheck case6RowBlockCheck 67 1 = true :=
  case6BoundedRows_check 67 (by decide +kernel)

private theorem case6SourceBlock67RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry128.2))) && (((sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry180.2)))) = true := by decide +kernel

theorem case6SourceBlock67RowsPart0Item0 : case6RowOk ((67,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock67KeysPart0Item0 : decide (((67,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock67RowsPart0Item1 : case6RowOk ((67,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock67KeysPart0Item1 : decide (((67,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock67RowsPart0Item2 : case6RowOk ((67,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock67KeysPart0Item2 : decide (((67,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock67RowsPart0Item3 : case6RowOk ((67,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock67KeysPart0Item3 : decide (((67,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock67RowsPart0 : case6RowsForBlock67Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock67Part0, List.all_cons, List.all_nil, case6SourceBlock67RowsPart0Item0, case6SourceBlock67RowsPart0Item1, case6SourceBlock67RowsPart0Item2, case6SourceBlock67RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock67KeysPart0 :
    case6RowsForBlock67Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((67,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock67KeysPart0Item0 (case6BoolAndTrue case6SourceBlock67KeysPart0Item1 (case6BoolAndTrue case6SourceBlock67KeysPart0Item2 (case6BoolAndTrue case6SourceBlock67KeysPart0Item3 rfl))))

theorem case6SourceBlock67RowsPart1Item0 : case6RowOk ((67,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock67KeysPart1Item0 : decide (((67,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock67RowsPart1Item1 : case6RowOk ((67,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock67KeysPart1Item1 : decide (((67,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock67RowsPart1Item2 : case6RowOk ((67,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock67KeysPart1Item2 : decide (((67,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock67RowsPart1Item3 : case6RowOk ((67,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock67KeysPart1Item3 : decide (((67,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock67RowsPart1 : case6RowsForBlock67Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock67Part1, List.all_cons, List.all_nil, case6SourceBlock67RowsPart1Item0, case6SourceBlock67RowsPart1Item1, case6SourceBlock67RowsPart1Item2, case6SourceBlock67RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock67KeysPart1 :
    case6RowsForBlock67Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((67,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock67KeysPart1Item0 (case6BoolAndTrue case6SourceBlock67KeysPart1Item1 (case6BoolAndTrue case6SourceBlock67KeysPart1Item2 (case6BoolAndTrue case6SourceBlock67KeysPart1Item3 rfl))))

private theorem case6SourceBlock67RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry183.2)) && ((sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry184.2) && ((sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 67) case6BEntry187.2)))) = true := by decide +kernel

theorem case6SourceBlock67RowsPart2Item0 : case6RowOk ((67,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart2Item0_batch).1).1)
theorem case6SourceBlock67KeysPart2Item0 : decide (((67,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock67RowsPart2Item1 : case6RowOk ((67,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart2Item0_batch).1).2)
theorem case6SourceBlock67KeysPart2Item1 : decide (((67,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock67RowsPart2Item2 : case6RowOk ((67,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart2Item0_batch).2).1)
theorem case6SourceBlock67KeysPart2Item2 : decide (((67,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock67RowsPart2Item3 : case6RowOk ((67,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock67KeysPart2Item3 : decide (((67,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock67RowsPart2 : case6RowsForBlock67Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock67Part2, List.all_cons, List.all_nil, case6SourceBlock67RowsPart2Item0, case6SourceBlock67RowsPart2Item1, case6SourceBlock67RowsPart2Item2, case6SourceBlock67RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock67KeysPart2 :
    case6RowsForBlock67Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((67,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((67,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock67KeysPart2Item0 (case6BoolAndTrue case6SourceBlock67KeysPart2Item1 (case6BoolAndTrue case6SourceBlock67KeysPart2Item2 (case6BoolAndTrue case6SourceBlock67KeysPart2Item3 rfl))))

theorem case6SourceBlock67RowsPart3Item0 : case6RowOk ((67,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((67,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock67RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock67KeysPart3Item0 : decide (((67,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((67,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock67RowsPart3 : case6RowsForBlock67Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock67Part3, List.all_cons, List.all_nil, case6SourceBlock67RowsPart3Item0, Bool.true_and]

theorem case6SourceBlock67KeysPart3 :
    case6RowsForBlock67Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((67,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock67KeysPart3Item0 rfl)

theorem case6SourceBlock67Rows :
    case6RangeCheck case6ActualBlockRowsOK 67 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock67.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock67 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock67RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock67RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock67RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock67RowsPart0 p hp

theorem case6SourceBlock67Keys :
    case6RangeCheck case6ActualBlockKeysOK 67 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock67.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock67 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock67KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock67KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock67KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock67KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock68Enum :
    case6RangeCheck case6RowBlockCheck 68 1 = true :=
  case6BoundedRows_check 68 (by decide +kernel)

private theorem case6SourceBlock68RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry177.2)) && ((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry179.2))) && (((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry180.2) && (sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry181.2)) && ((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry182.2) && (sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry183.2)))) = true := by decide +kernel

theorem case6SourceBlock68RowsPart0Item0 : case6RowOk ((68,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock68KeysPart0Item0 : decide (((68,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock68RowsPart0Item1 : case6RowOk ((68,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock68KeysPart0Item1 : decide (((68,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock68RowsPart0Item2 : case6RowOk ((68,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock68KeysPart0Item2 : decide (((68,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock68RowsPart0Item3 : case6RowOk ((68,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock68KeysPart0Item3 : decide (((68,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock68RowsPart0 : case6RowsForBlock68Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock68Part0, List.all_cons, List.all_nil, case6SourceBlock68RowsPart0Item0, case6SourceBlock68RowsPart0Item1, case6SourceBlock68RowsPart0Item2, case6SourceBlock68RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock68KeysPart0 :
    case6RowsForBlock68Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((68,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock68KeysPart0Item0 (case6BoolAndTrue case6SourceBlock68KeysPart0Item1 (case6BoolAndTrue case6SourceBlock68KeysPart0Item2 (case6BoolAndTrue case6SourceBlock68KeysPart0Item3 rfl))))

theorem case6SourceBlock68RowsPart1Item0 : case6RowOk ((68,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock68KeysPart1Item0 : decide (((68,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock68RowsPart1Item1 : case6RowOk ((68,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock68KeysPart1Item1 : decide (((68,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock68RowsPart1Item2 : case6RowOk ((68,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock68KeysPart1Item2 : decide (((68,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock68RowsPart1Item3 : case6RowOk ((68,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock68KeysPart1Item3 : decide (((68,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock68RowsPart1 : case6RowsForBlock68Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock68Part1, List.all_cons, List.all_nil, case6SourceBlock68RowsPart1Item0, case6SourceBlock68RowsPart1Item1, case6SourceBlock68RowsPart1Item2, case6SourceBlock68RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock68KeysPart1 :
    case6RowsForBlock68Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((68,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock68KeysPart1Item0 (case6BoolAndTrue case6SourceBlock68KeysPart1Item1 (case6BoolAndTrue case6SourceBlock68KeysPart1Item2 (case6BoolAndTrue case6SourceBlock68KeysPart1Item3 rfl))))

private theorem case6SourceBlock68RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry184.2) && ((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry186.2))) && (((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry188.2)) && ((sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 68) case6BEntry199.2)))) = true := by decide +kernel

theorem case6SourceBlock68RowsPart2Item0 : case6RowOk ((68,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart2Item0_batch).1).1)
theorem case6SourceBlock68KeysPart2Item0 : decide (((68,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock68RowsPart2Item1 : case6RowOk ((68,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock68KeysPart2Item1 : decide (((68,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock68RowsPart2Item2 : case6RowOk ((68,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock68KeysPart2Item2 : decide (((68,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock68RowsPart2Item3 : case6RowOk ((68,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock68KeysPart2Item3 : decide (((68,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock68RowsPart2 : case6RowsForBlock68Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock68Part2, List.all_cons, List.all_nil, case6SourceBlock68RowsPart2Item0, case6SourceBlock68RowsPart2Item1, case6SourceBlock68RowsPart2Item2, case6SourceBlock68RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock68KeysPart2 :
    case6RowsForBlock68Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((68,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock68KeysPart2Item0 (case6BoolAndTrue case6SourceBlock68KeysPart2Item1 (case6BoolAndTrue case6SourceBlock68KeysPart2Item2 (case6BoolAndTrue case6SourceBlock68KeysPart2Item3 rfl))))

theorem case6SourceBlock68RowsPart3Item0 : case6RowOk ((68,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock68KeysPart3Item0 : decide (((68,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock68RowsPart3Item1 : case6RowOk ((68,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock68KeysPart3Item1 : decide (((68,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock68RowsPart3Item2 : case6RowOk ((68,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((68,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock68RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock68KeysPart3Item2 : decide (((68,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((68,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock68RowsPart3 : case6RowsForBlock68Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock68Part3, List.all_cons, List.all_nil, case6SourceBlock68RowsPart3Item0, case6SourceBlock68RowsPart3Item1, case6SourceBlock68RowsPart3Item2, Bool.true_and]

theorem case6SourceBlock68KeysPart3 :
    case6RowsForBlock68Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((68,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((68,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock68KeysPart3Item0 (case6BoolAndTrue case6SourceBlock68KeysPart3Item1 (case6BoolAndTrue case6SourceBlock68KeysPart3Item2 rfl)))

theorem case6SourceBlock68Rows :
    case6RangeCheck case6ActualBlockRowsOK 68 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock68.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock68 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock68RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock68RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock68RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock68RowsPart0 p hp

theorem case6SourceBlock68Keys :
    case6RangeCheck case6ActualBlockKeysOK 68 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock68.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock68 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock68KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock68KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock68KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock68KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock69Enum :
    case6RangeCheck case6RowBlockCheck 69 1 = true :=
  case6BoundedRows_check 69 (by decide +kernel)

private theorem case6SourceBlock69RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry180.2))) && (((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry182.2)) && ((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry183.2)))) = true := by decide +kernel

theorem case6SourceBlock69RowsPart0Item0 : case6RowOk ((69,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock69KeysPart0Item0 : decide (((69,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock69RowsPart0Item1 : case6RowOk ((69,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock69KeysPart0Item1 : decide (((69,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock69RowsPart0Item2 : case6RowOk ((69,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock69KeysPart0Item2 : decide (((69,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock69RowsPart0Item3 : case6RowOk ((69,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock69KeysPart0Item3 : decide (((69,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock69RowsPart0 : case6RowsForBlock69Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock69Part0, List.all_cons, List.all_nil, case6SourceBlock69RowsPart0Item0, case6SourceBlock69RowsPart0Item1, case6SourceBlock69RowsPart0Item2, case6SourceBlock69RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock69KeysPart0 :
    case6RowsForBlock69Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((69,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock69KeysPart0Item0 (case6BoolAndTrue case6SourceBlock69KeysPart0Item1 (case6BoolAndTrue case6SourceBlock69KeysPart0Item2 (case6BoolAndTrue case6SourceBlock69KeysPart0Item3 rfl))))

theorem case6SourceBlock69RowsPart1Item0 : case6RowOk ((69,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock69KeysPart1Item0 : decide (((69,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock69RowsPart1Item1 : case6RowOk ((69,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock69KeysPart1Item1 : decide (((69,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock69RowsPart1Item2 : case6RowOk ((69,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock69KeysPart1Item2 : decide (((69,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock69RowsPart1Item3 : case6RowOk ((69,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock69KeysPart1Item3 : decide (((69,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock69RowsPart1 : case6RowsForBlock69Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock69Part1, List.all_cons, List.all_nil, case6SourceBlock69RowsPart1Item0, case6SourceBlock69RowsPart1Item1, case6SourceBlock69RowsPart1Item2, case6SourceBlock69RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock69KeysPart1 :
    case6RowsForBlock69Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((69,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock69KeysPart1Item0 (case6BoolAndTrue case6SourceBlock69KeysPart1Item1 (case6BoolAndTrue case6SourceBlock69KeysPart1Item2 (case6BoolAndTrue case6SourceBlock69KeysPart1Item3 rfl))))

private theorem case6SourceBlock69RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry185.2)) && ((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry186.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry190.2))) && (((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry188.2)) && ((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry191.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry192.2)))) = true := by decide +kernel

theorem case6SourceBlock69RowsPart2Item0 : case6RowOk ((69,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock69KeysPart2Item0 : decide (((69,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock69RowsPart2Item1 : case6RowOk ((69,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock69KeysPart2Item1 : decide (((69,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock69RowsPart2Item2 : case6RowOk ((69,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock69KeysPart2Item2 : decide (((69,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock69RowsPart2Item3 : case6RowOk ((69,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock69KeysPart2Item3 : decide (((69,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock69RowsPart2 : case6RowsForBlock69Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock69Part2, List.all_cons, List.all_nil, case6SourceBlock69RowsPart2Item0, case6SourceBlock69RowsPart2Item1, case6SourceBlock69RowsPart2Item2, case6SourceBlock69RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock69KeysPart2 :
    case6RowsForBlock69Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((69,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock69KeysPart2Item0 (case6BoolAndTrue case6SourceBlock69KeysPart2Item1 (case6BoolAndTrue case6SourceBlock69KeysPart2Item2 (case6BoolAndTrue case6SourceBlock69KeysPart2Item3 rfl))))

theorem case6SourceBlock69RowsPart3Item0 : case6RowOk ((69,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock69KeysPart3Item0 : decide (((69,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock69RowsPart3Item1 : case6RowOk ((69,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock69KeysPart3Item1 : decide (((69,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock69RowsPart3Item2 : case6RowOk ((69,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock69KeysPart3Item2 : decide (((69,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock69RowsPart3Item3 : case6RowOk ((69,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock69KeysPart3Item3 : decide (((69,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock69RowsPart3 : case6RowsForBlock69Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock69Part3, List.all_cons, List.all_nil, case6SourceBlock69RowsPart3Item0, case6SourceBlock69RowsPart3Item1, case6SourceBlock69RowsPart3Item2, case6SourceBlock69RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock69KeysPart3 :
    case6RowsForBlock69Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((69,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock69KeysPart3Item0 (case6BoolAndTrue case6SourceBlock69KeysPart3Item1 (case6BoolAndTrue case6SourceBlock69KeysPart3Item2 (case6BoolAndTrue case6SourceBlock69KeysPart3Item3 rfl))))

private theorem case6SourceBlock69RowsPart4Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry193.2) && ((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry199.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry200.2))) && (((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry208.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry201.2)) && ((sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry210.2) && (sparseRow (case6LookupBlock case6BlockCache 69) case6BEntry213.2)))) = true := by decide +kernel

theorem case6SourceBlock69RowsPart4Item0 : case6RowOk ((69,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart4Item0_batch).1).1)
theorem case6SourceBlock69KeysPart4Item0 : decide (((69,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock69RowsPart4Item1 : case6RowOk ((69,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock69KeysPart4Item1 : decide (((69,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock69RowsPart4Item2 : case6RowOk ((69,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock69KeysPart4Item2 : decide (((69,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock69RowsPart4Item3 : case6RowOk ((69,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock69KeysPart4Item3 : decide (((69,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock69RowsPart4 : case6RowsForBlock69Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock69Part4, List.all_cons, List.all_nil, case6SourceBlock69RowsPart4Item0, case6SourceBlock69RowsPart4Item1, case6SourceBlock69RowsPart4Item2, case6SourceBlock69RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock69KeysPart4 :
    case6RowsForBlock69Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((69,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock69KeysPart4Item0 (case6BoolAndTrue case6SourceBlock69KeysPart4Item1 (case6BoolAndTrue case6SourceBlock69KeysPart4Item2 (case6BoolAndTrue case6SourceBlock69KeysPart4Item3 rfl))))

theorem case6SourceBlock69RowsPart5Item0 : case6RowOk ((69,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock69KeysPart5Item0 : decide (((69,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock69RowsPart5Item1 : case6RowOk ((69,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock69KeysPart5Item1 : decide (((69,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock69RowsPart5Item2 : case6RowOk ((69,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((69,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock69RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock69KeysPart5Item2 : decide (((69,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((69,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213 (by decide))

theorem case6SourceBlock69RowsPart5 : case6RowsForBlock69Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock69Part5, List.all_cons, List.all_nil, case6SourceBlock69RowsPart5Item0, case6SourceBlock69RowsPart5Item1, case6SourceBlock69RowsPart5Item2, Bool.true_and]

theorem case6SourceBlock69KeysPart5 :
    case6RowsForBlock69Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((69,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((69,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock69KeysPart5Item0 (case6BoolAndTrue case6SourceBlock69KeysPart5Item1 (case6BoolAndTrue case6SourceBlock69KeysPart5Item2 rfl)))

theorem case6SourceBlock69Rows :
    case6RangeCheck case6ActualBlockRowsOK 69 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock69.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock69 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock69RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock69RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock69RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock69RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock69RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock69RowsPart0 p hp

theorem case6SourceBlock69Keys :
    case6RangeCheck case6ActualBlockKeysOK 69 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock69.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock69 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock69KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock69KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock69KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock69KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock69KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock69KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock70Enum :
    case6RangeCheck case6RowBlockCheck 70 1 = true :=
  case6BoundedRows_check 70 (by decide +kernel)

private theorem case6SourceBlock70RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry129.2)))) = true := by decide +kernel

theorem case6SourceBlock70RowsPart0Item0 : case6RowOk ((70,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock70KeysPart0Item0 : decide (((70,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock70RowsPart0Item1 : case6RowOk ((70,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock70KeysPart0Item1 : decide (((70,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock70RowsPart0Item2 : case6RowOk ((70,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock70KeysPart0Item2 : decide (((70,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock70RowsPart0Item3 : case6RowOk ((70,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock70KeysPart0Item3 : decide (((70,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock70RowsPart0 : case6RowsForBlock70Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock70Part0, List.all_cons, List.all_nil, case6SourceBlock70RowsPart0Item0, case6SourceBlock70RowsPart0Item1, case6SourceBlock70RowsPart0Item2, case6SourceBlock70RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock70KeysPart0 :
    case6RowsForBlock70Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((70,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock70KeysPart0Item0 (case6BoolAndTrue case6SourceBlock70KeysPart0Item1 (case6BoolAndTrue case6SourceBlock70KeysPart0Item2 (case6BoolAndTrue case6SourceBlock70KeysPart0Item3 rfl))))

theorem case6SourceBlock70RowsPart1Item0 : case6RowOk ((70,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock70KeysPart1Item0 : decide (((70,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock70RowsPart1Item1 : case6RowOk ((70,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock70KeysPart1Item1 : decide (((70,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock70RowsPart1Item2 : case6RowOk ((70,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock70KeysPart1Item2 : decide (((70,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock70RowsPart1Item3 : case6RowOk ((70,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock70KeysPart1Item3 : decide (((70,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock70RowsPart1 : case6RowsForBlock70Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock70Part1, List.all_cons, List.all_nil, case6SourceBlock70RowsPart1Item0, case6SourceBlock70RowsPart1Item1, case6SourceBlock70RowsPart1Item2, case6SourceBlock70RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock70KeysPart1 :
    case6RowsForBlock70Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((70,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock70KeysPart1Item0 (case6BoolAndTrue case6SourceBlock70KeysPart1Item1 (case6BoolAndTrue case6SourceBlock70KeysPart1Item2 (case6BoolAndTrue case6SourceBlock70KeysPart1Item3 rfl))))

private theorem case6SourceBlock70RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry130.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry131.2)) && ((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry137.2))) && (((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry148.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry149.2)) && ((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry150.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry155.2)))) = true := by decide +kernel

theorem case6SourceBlock70RowsPart2Item0 : case6RowOk ((70,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock70KeysPart2Item0 : decide (((70,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock70RowsPart2Item1 : case6RowOk ((70,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock70KeysPart2Item1 : decide (((70,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock70RowsPart2Item2 : case6RowOk ((70,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock70KeysPart2Item2 : decide (((70,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock70RowsPart2Item3 : case6RowOk ((70,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock70KeysPart2Item3 : decide (((70,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock70RowsPart2 : case6RowsForBlock70Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock70Part2, List.all_cons, List.all_nil, case6SourceBlock70RowsPart2Item0, case6SourceBlock70RowsPart2Item1, case6SourceBlock70RowsPart2Item2, case6SourceBlock70RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock70KeysPart2 :
    case6RowsForBlock70Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((70,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock70KeysPart2Item0 (case6BoolAndTrue case6SourceBlock70KeysPart2Item1 (case6BoolAndTrue case6SourceBlock70KeysPart2Item2 (case6BoolAndTrue case6SourceBlock70KeysPart2Item3 rfl))))

theorem case6SourceBlock70RowsPart3Item0 : case6RowOk ((70,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock70KeysPart3Item0 : decide (((70,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock70RowsPart3Item1 : case6RowOk ((70,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock70KeysPart3Item1 : decide (((70,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock70RowsPart3Item2 : case6RowOk ((70,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock70KeysPart3Item2 : decide (((70,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock70RowsPart3Item3 : case6RowOk ((70,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock70RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock70KeysPart3Item3 : decide (((70,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock70RowsPart3 : case6RowsForBlock70Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock70Part3, List.all_cons, List.all_nil, case6SourceBlock70RowsPart3Item0, case6SourceBlock70RowsPart3Item1, case6SourceBlock70RowsPart3Item2, case6SourceBlock70RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock70KeysPart3 :
    case6RowsForBlock70Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((70,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock70KeysPart3Item0 (case6BoolAndTrue case6SourceBlock70KeysPart3Item1 (case6BoolAndTrue case6SourceBlock70KeysPart3Item2 (case6BoolAndTrue case6SourceBlock70KeysPart3Item3 rfl))))

private theorem case6SourceBlock70RowsPart4Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 70) case6BEntry178.2)) = true := by decide +kernel

theorem case6SourceBlock70RowsPart4Item0 : case6RowOk ((70,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock70RowsPart4Item0_batch).1)
theorem case6SourceBlock70KeysPart4Item0 : decide (((70,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock70RowsPart4Item1 : case6RowOk ((70,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((70,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock70RowsPart4Item0_batch).2)
theorem case6SourceBlock70KeysPart4Item1 : decide (((70,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((70,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock70RowsPart4 : case6RowsForBlock70Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock70Part4, List.all_cons, List.all_nil, case6SourceBlock70RowsPart4Item0, case6SourceBlock70RowsPart4Item1, Bool.true_and]

theorem case6SourceBlock70KeysPart4 :
    case6RowsForBlock70Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((70,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((70,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock70KeysPart4Item0 (case6BoolAndTrue case6SourceBlock70KeysPart4Item1 rfl))

theorem case6SourceBlock70Rows :
    case6RangeCheck case6ActualBlockRowsOK 70 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock70.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock70 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock70RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock70RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock70RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock70RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock70RowsPart0 p hp

theorem case6SourceBlock70Keys :
    case6RangeCheck case6ActualBlockKeysOK 70 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock70.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock70 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock70KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock70KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock70KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock70KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock70KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock71Enum :
    case6RangeCheck case6RowBlockCheck 71 1 = true :=
  case6BoundedRows_check 71 (by decide +kernel)

private theorem case6SourceBlock71RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry129.2)) && ((sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry178.2)))) = true := by decide +kernel

theorem case6SourceBlock71RowsPart0Item0 : case6RowOk ((71,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock71KeysPart0Item0 : decide (((71,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock71RowsPart0Item1 : case6RowOk ((71,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock71KeysPart0Item1 : decide (((71,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock71RowsPart0Item2 : case6RowOk ((71,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock71KeysPart0Item2 : decide (((71,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock71RowsPart0Item3 : case6RowOk ((71,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock71KeysPart0Item3 : decide (((71,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock71RowsPart0 : case6RowsForBlock71Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock71Part0, List.all_cons, List.all_nil, case6SourceBlock71RowsPart0Item0, case6SourceBlock71RowsPart0Item1, case6SourceBlock71RowsPart0Item2, case6SourceBlock71RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock71KeysPart0 :
    case6RowsForBlock71Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((71,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((71,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((71,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((71,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock71KeysPart0Item0 (case6BoolAndTrue case6SourceBlock71KeysPart0Item1 (case6BoolAndTrue case6SourceBlock71KeysPart0Item2 (case6BoolAndTrue case6SourceBlock71KeysPart0Item3 rfl))))

theorem case6SourceBlock71RowsPart1Item0 : case6RowOk ((71,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock71KeysPart1Item0 : decide (((71,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock71RowsPart1Item1 : case6RowOk ((71,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock71KeysPart1Item1 : decide (((71,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock71RowsPart1Item2 : case6RowOk ((71,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock71KeysPart1Item2 : decide (((71,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock71RowsPart1Item3 : case6RowOk ((71,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock71RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock71KeysPart1Item3 : decide (((71,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock71RowsPart1 : case6RowsForBlock71Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock71Part1, List.all_cons, List.all_nil, case6SourceBlock71RowsPart1Item0, case6SourceBlock71RowsPart1Item1, case6SourceBlock71RowsPart1Item2, case6SourceBlock71RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock71KeysPart1 :
    case6RowsForBlock71Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((71,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((71,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((71,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((71,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock71KeysPart1Item0 (case6BoolAndTrue case6SourceBlock71KeysPart1Item1 (case6BoolAndTrue case6SourceBlock71KeysPart1Item2 (case6BoolAndTrue case6SourceBlock71KeysPart1Item3 rfl))))

private theorem case6SourceBlock71RowsPart2Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 71) case6BEntry183.2)) = true := by decide +kernel

theorem case6SourceBlock71RowsPart2Item0 : case6RowOk ((71,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock71RowsPart2Item0_batch).1)
theorem case6SourceBlock71KeysPart2Item0 : decide (((71,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock71RowsPart2Item1 : case6RowOk ((71,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((71,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock71RowsPart2Item0_batch).2)
theorem case6SourceBlock71KeysPart2Item1 : decide (((71,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((71,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock71RowsPart2 : case6RowsForBlock71Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock71Part2, List.all_cons, List.all_nil, case6SourceBlock71RowsPart2Item0, case6SourceBlock71RowsPart2Item1, Bool.true_and]

theorem case6SourceBlock71KeysPart2 :
    case6RowsForBlock71Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((71,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((71,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock71KeysPart2Item0 (case6BoolAndTrue case6SourceBlock71KeysPart2Item1 rfl))

theorem case6SourceBlock71Rows :
    case6RangeCheck case6ActualBlockRowsOK 71 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock71.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock71 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock71RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock71RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock71RowsPart0 p hp

theorem case6SourceBlock71Keys :
    case6RangeCheck case6ActualBlockKeysOK 71 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock71.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock71 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock71KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock71KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock71KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
