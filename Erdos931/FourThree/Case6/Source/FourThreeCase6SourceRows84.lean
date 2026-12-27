module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock84Enum :
    case6RangeCheck case6RowBlockCheck 84 1 = true :=
  case6BoundedRows_check 84 (by decide +kernel)

private theorem case6SourceBlock84RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 84) case6BEntry177.2) && ((sparseRow (case6LookupBlock case6BlockCache 84) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 84) case6BEntry179.2))) && (((sparseRow (case6LookupBlock case6BlockCache 84) case6BEntry180.2) && (sparseRow (case6LookupBlock case6BlockCache 84) case6BEntry183.2)) && ((sparseRow (case6LookupBlock case6BlockCache 84) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 84) case6BEntry193.2)))) = true := by decide +kernel

theorem case6SourceBlock84RowsPart0Item0 : case6RowOk ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock84RowsPart0Item0_batch).1).1)
theorem case6SourceBlock84KeysPart0Item0 : decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock84RowsPart0Item1 : case6RowOk ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock84RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock84KeysPart0Item1 : decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock84RowsPart0Item2 : case6RowOk ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock84RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock84KeysPart0Item2 : decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock84RowsPart0Item3 : case6RowOk ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock84RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock84KeysPart0Item3 : decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock84RowsPart0 : case6RowsForBlock84Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock84Part0, List.all_cons, List.all_nil, case6SourceBlock84RowsPart0Item0, case6SourceBlock84RowsPart0Item1, case6SourceBlock84RowsPart0Item2, case6SourceBlock84RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock84KeysPart0 :
    case6RowsForBlock84Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock84KeysPart0Item0 (case6BoolAndTrue case6SourceBlock84KeysPart0Item1 (case6BoolAndTrue case6SourceBlock84KeysPart0Item2 (case6BoolAndTrue case6SourceBlock84KeysPart0Item3 rfl))))

theorem case6SourceBlock84RowsPart1Item0 : case6RowOk ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock84RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock84KeysPart1Item0 : decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock84RowsPart1Item1 : case6RowOk ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock84RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock84KeysPart1Item1 : decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock84RowsPart1Item2 : case6RowOk ((84,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((84,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock84RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock84KeysPart1Item2 : decide (((84,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((84,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock84RowsPart1 : case6RowsForBlock84Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock84Part1, List.all_cons, List.all_nil, case6SourceBlock84RowsPart1Item0, case6SourceBlock84RowsPart1Item1, case6SourceBlock84RowsPart1Item2, Bool.true_and]

theorem case6SourceBlock84KeysPart1 :
    case6RowsForBlock84Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((84,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock84KeysPart1Item0 (case6BoolAndTrue case6SourceBlock84KeysPart1Item1 (case6BoolAndTrue case6SourceBlock84KeysPart1Item2 rfl)))

theorem case6SourceBlock84Rows :
    case6RangeCheck case6ActualBlockRowsOK 84 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock84.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock84RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock84RowsPart0 p hp

theorem case6SourceBlock84Keys :
    case6RangeCheck case6ActualBlockKeysOK 84 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock84.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock84KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock84KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock85Enum :
    case6RangeCheck case6RowBlockCheck 85 1 = true :=
  case6BoundedRows_check 85 (by decide +kernel)

private theorem case6SourceBlock85RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 85) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 85) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 85) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 85) case6BEntry128.2))) = true := by decide +kernel

theorem case6SourceBlock85RowsPart0Item0 : case6RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock85RowsPart0Item0_batch).1).1)
theorem case6SourceBlock85KeysPart0Item0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock85RowsPart0Item1 : case6RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock85RowsPart0Item0_batch).1).2)
theorem case6SourceBlock85KeysPart0Item1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock85RowsPart0Item2 : case6RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock85RowsPart0Item0_batch).2).1)
theorem case6SourceBlock85KeysPart0Item2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock85RowsPart0Item3 : case6RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock85RowsPart0Item0_batch).2).2)
theorem case6SourceBlock85KeysPart0Item3 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock85RowsPart0 : case6RowsForBlock85Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock85Part0, List.all_cons, List.all_nil, case6SourceBlock85RowsPart0Item0, case6SourceBlock85RowsPart0Item1, case6SourceBlock85RowsPart0Item2, case6SourceBlock85RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock85KeysPart0 :
    case6RowsForBlock85Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock85KeysPart0Item0 (case6BoolAndTrue case6SourceBlock85KeysPart0Item1 (case6BoolAndTrue case6SourceBlock85KeysPart0Item2 (case6BoolAndTrue case6SourceBlock85KeysPart0Item3 rfl))))

theorem case6SourceBlock85Rows :
    case6RangeCheck case6ActualBlockRowsOK 85 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock85.all case6RowOk) = true
  exact case6SourceBlock85RowsPart0

theorem case6SourceBlock85Keys :
    case6RangeCheck case6ActualBlockKeysOK 85 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock85.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock85KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock86Enum :
    case6RangeCheck case6RowBlockCheck 86 1 = true :=
  case6BoundedRows_check 86 (by decide +kernel)

private theorem case6SourceBlock86RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 86) case6BEntry118.2) = true := by decide +kernel

theorem case6SourceBlock86RowsPart0Item0 : case6RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero case6SourceBlock86RowsPart0Item0_batch)
theorem case6SourceBlock86KeysPart0Item0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock86RowsPart0 : case6RowsForBlock86Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock86Part0, List.all_cons, List.all_nil, case6SourceBlock86RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock86KeysPart0 :
    case6RowsForBlock86Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock86KeysPart0Item0 rfl)

theorem case6SourceBlock86Rows :
    case6RangeCheck case6ActualBlockRowsOK 86 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock86.all case6RowOk) = true
  exact case6SourceBlock86RowsPart0

theorem case6SourceBlock86Keys :
    case6RangeCheck case6ActualBlockKeysOK 86 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock86.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock86KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock87Enum :
    case6RangeCheck case6RowBlockCheck 87 1 = true :=
  case6BoundedRows_check 87 (by decide +kernel)

private theorem case6SourceBlock87RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 87) case6BEntry177.2) = true := by decide +kernel

theorem case6SourceBlock87RowsPart0Item0 : case6RowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero case6SourceBlock87RowsPart0Item0_batch)
theorem case6SourceBlock87KeysPart0Item0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock87RowsPart0 : case6RowsForBlock87Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock87Part0, List.all_cons, List.all_nil, case6SourceBlock87RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock87KeysPart0 :
    case6RowsForBlock87Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock87KeysPart0Item0 rfl)

theorem case6SourceBlock87Rows :
    case6RangeCheck case6ActualBlockRowsOK 87 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock87.all case6RowOk) = true
  exact case6SourceBlock87RowsPart0

theorem case6SourceBlock87Keys :
    case6RangeCheck case6ActualBlockKeysOK 87 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock87.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock87KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock88Enum :
    case6RangeCheck case6RowBlockCheck 88 1 = true :=
  case6BoundedRows_check 88 (by decide +kernel)

private theorem case6SourceBlock88RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 88) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 88) case6BEntry178.2)) = true := by decide +kernel

theorem case6SourceBlock88RowsPart0Item0 : case6RowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock88RowsPart0Item0_batch).1)
theorem case6SourceBlock88KeysPart0Item0 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock88RowsPart0Item1 : case6RowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock88RowsPart0Item0_batch).2)
theorem case6SourceBlock88KeysPart0Item1 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock88RowsPart0 : case6RowsForBlock88Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock88Part0, List.all_cons, List.all_nil, case6SourceBlock88RowsPart0Item0, case6SourceBlock88RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock88KeysPart0 :
    case6RowsForBlock88Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock88KeysPart0Item0 (case6BoolAndTrue case6SourceBlock88KeysPart0Item1 rfl))

theorem case6SourceBlock88Rows :
    case6RangeCheck case6ActualBlockRowsOK 88 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock88.all case6RowOk) = true
  exact case6SourceBlock88RowsPart0

theorem case6SourceBlock88Keys :
    case6RangeCheck case6ActualBlockKeysOK 88 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock88.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock88KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock89Enum :
    case6RangeCheck case6RowBlockCheck 89 1 = true :=
  case6BoundedRows_check 89 (by decide +kernel)

private theorem case6SourceBlock89RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 89) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 89) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 89) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 89) case6BEntry183.2))) = true := by decide +kernel

theorem case6SourceBlock89RowsPart0Item0 : case6RowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock89RowsPart0Item0_batch).1).1)
theorem case6SourceBlock89KeysPart0Item0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock89RowsPart0Item1 : case6RowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock89RowsPart0Item0_batch).1).2)
theorem case6SourceBlock89KeysPart0Item1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock89RowsPart0Item2 : case6RowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock89RowsPart0Item0_batch).2).1)
theorem case6SourceBlock89KeysPart0Item2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock89RowsPart0Item3 : case6RowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock89RowsPart0Item0_batch).2).2)
theorem case6SourceBlock89KeysPart0Item3 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock89RowsPart0 : case6RowsForBlock89Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock89Part0, List.all_cons, List.all_nil, case6SourceBlock89RowsPart0Item0, case6SourceBlock89RowsPart0Item1, case6SourceBlock89RowsPart0Item2, case6SourceBlock89RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock89KeysPart0 :
    case6RowsForBlock89Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock89KeysPart0Item0 (case6BoolAndTrue case6SourceBlock89KeysPart0Item1 (case6BoolAndTrue case6SourceBlock89KeysPart0Item2 (case6BoolAndTrue case6SourceBlock89KeysPart0Item3 rfl))))

theorem case6SourceBlock89Rows :
    case6RangeCheck case6ActualBlockRowsOK 89 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock89.all case6RowOk) = true
  exact case6SourceBlock89RowsPart0

theorem case6SourceBlock89Keys :
    case6RangeCheck case6ActualBlockKeysOK 89 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock89.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock89KeysPart0

end Conjectures.Erdos.P931.FourThree
