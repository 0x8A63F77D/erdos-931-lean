module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock78Enum :
    case6RangeCheck case6RowBlockCheck 78 1 = true :=
  case6BoundedRows_check 78 (by decide +kernel)

private theorem case6SourceBlock78RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 78) case6BEntry177.2) && ((sparseRow (case6LookupBlock case6BlockCache 78) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 78) case6BEntry179.2))) && ((sparseRow (case6LookupBlock case6BlockCache 78) case6BEntry180.2) && ((sparseRow (case6LookupBlock case6BlockCache 78) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 78) case6BEntry184.2)))) = true := by decide +kernel

theorem case6SourceBlock78RowsPart0Item0 : case6RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock78RowsPart0Item0_batch).1).1)
theorem case6SourceBlock78KeysPart0Item0 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock78RowsPart0Item1 : case6RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock78RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock78KeysPart0Item1 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock78RowsPart0Item2 : case6RowOk ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock78RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock78KeysPart0Item2 : decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock78RowsPart0Item3 : case6RowOk ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock78RowsPart0Item0_batch).2).1)
theorem case6SourceBlock78KeysPart0Item3 : decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock78RowsPart0 : case6RowsForBlock78Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock78Part0, List.all_cons, List.all_nil, case6SourceBlock78RowsPart0Item0, case6SourceBlock78RowsPart0Item1, case6SourceBlock78RowsPart0Item2, case6SourceBlock78RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock78KeysPart0 :
    case6RowsForBlock78Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock78KeysPart0Item0 (case6BoolAndTrue case6SourceBlock78KeysPart0Item1 (case6BoolAndTrue case6SourceBlock78KeysPart0Item2 (case6BoolAndTrue case6SourceBlock78KeysPart0Item3 rfl))))

theorem case6SourceBlock78RowsPart1Item0 : case6RowOk ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock78RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock78KeysPart1Item0 : decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock78RowsPart1Item1 : case6RowOk ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock78RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock78KeysPart1Item1 : decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock78RowsPart1 : case6RowsForBlock78Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock78Part1, List.all_cons, List.all_nil, case6SourceBlock78RowsPart1Item0, case6SourceBlock78RowsPart1Item1, Bool.true_and]

theorem case6SourceBlock78KeysPart1 :
    case6RowsForBlock78Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock78KeysPart1Item0 (case6BoolAndTrue case6SourceBlock78KeysPart1Item1 rfl))

theorem case6SourceBlock78Rows :
    case6RangeCheck case6ActualBlockRowsOK 78 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock78.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock78RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock78RowsPart0 p hp

theorem case6SourceBlock78Keys :
    case6RangeCheck case6ActualBlockKeysOK 78 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock78.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock78KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock78KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock79Enum :
    case6RangeCheck case6RowBlockCheck 79 1 = true :=
  case6BoundedRows_check 79 (by decide +kernel)

private theorem case6SourceBlock79RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry180.2))) && (((sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry183.2)) && ((sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry185.2)))) = true := by decide +kernel

theorem case6SourceBlock79RowsPart0Item0 : case6RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock79KeysPart0Item0 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock79RowsPart0Item1 : case6RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock79KeysPart0Item1 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock79RowsPart0Item2 : case6RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock79KeysPart0Item2 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock79RowsPart0Item3 : case6RowOk ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock79KeysPart0Item3 : decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock79RowsPart0 : case6RowsForBlock79Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock79Part0, List.all_cons, List.all_nil, case6SourceBlock79RowsPart0Item0, case6SourceBlock79RowsPart0Item1, case6SourceBlock79RowsPart0Item2, case6SourceBlock79RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock79KeysPart0 :
    case6RowsForBlock79Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock79KeysPart0Item0 (case6BoolAndTrue case6SourceBlock79KeysPart0Item1 (case6BoolAndTrue case6SourceBlock79KeysPart0Item2 (case6BoolAndTrue case6SourceBlock79KeysPart0Item3 rfl))))

theorem case6SourceBlock79RowsPart1Item0 : case6RowOk ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock79KeysPart1Item0 : decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock79RowsPart1Item1 : case6RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock79KeysPart1Item1 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock79RowsPart1Item2 : case6RowOk ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock79KeysPart1Item2 : decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock79RowsPart1Item3 : case6RowOk ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock79KeysPart1Item3 : decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock79RowsPart1 : case6RowsForBlock79Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock79Part1, List.all_cons, List.all_nil, case6SourceBlock79RowsPart1Item0, case6SourceBlock79RowsPart1Item1, case6SourceBlock79RowsPart1Item2, case6SourceBlock79RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock79KeysPart1 :
    case6RowsForBlock79Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock79KeysPart1Item0 (case6BoolAndTrue case6SourceBlock79KeysPart1Item1 (case6BoolAndTrue case6SourceBlock79KeysPart1Item2 (case6BoolAndTrue case6SourceBlock79KeysPart1Item3 rfl))))

private theorem case6SourceBlock79RowsPart2Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry187.2) && ((sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 79) case6BEntry199.2))) = true := by decide +kernel

theorem case6SourceBlock79RowsPart2Item0 : case6RowOk ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock79RowsPart2Item0_batch).1)
theorem case6SourceBlock79KeysPart2Item0 : decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock79RowsPart2Item1 : case6RowOk ((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart2Item0_batch).2).1)
theorem case6SourceBlock79KeysPart2Item1 : decide (((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock79RowsPart2Item2 : case6RowOk ((79,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock79RowsPart2Item0_batch).2).2)
theorem case6SourceBlock79KeysPart2Item2 : decide (((79,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock79RowsPart2 : case6RowsForBlock79Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock79Part2, List.all_cons, List.all_nil, case6SourceBlock79RowsPart2Item0, case6SourceBlock79RowsPart2Item1, case6SourceBlock79RowsPart2Item2, Bool.true_and]

theorem case6SourceBlock79KeysPart2 :
    case6RowsForBlock79Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock79KeysPart2Item0 (case6BoolAndTrue case6SourceBlock79KeysPart2Item1 (case6BoolAndTrue case6SourceBlock79KeysPart2Item2 rfl)))

theorem case6SourceBlock79Rows :
    case6RangeCheck case6ActualBlockRowsOK 79 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock79.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock79RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock79RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock79RowsPart0 p hp

theorem case6SourceBlock79Keys :
    case6RangeCheck case6ActualBlockKeysOK 79 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock79.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock79KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock79KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock79KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock80Enum :
    case6RangeCheck case6RowBlockCheck 80 1 = true :=
  case6BoundedRows_check 80 (by decide +kernel)

private theorem case6SourceBlock80RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 80) case6BEntry118.2) && ((sparseRow (case6LookupBlock case6BlockCache 80) case6BEntry119.2) && (sparseRow (case6LookupBlock case6BlockCache 80) case6BEntry120.2))) && (((sparseRow (case6LookupBlock case6BlockCache 80) case6BEntry121.2) && (sparseRow (case6LookupBlock case6BlockCache 80) case6BEntry128.2)) && ((sparseRow (case6LookupBlock case6BlockCache 80) case6BEntry129.2) && (sparseRow (case6LookupBlock case6BlockCache 80) case6BEntry148.2)))) = true := by decide +kernel

theorem case6SourceBlock80RowsPart0Item0 : case6RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock80RowsPart0Item0_batch).1).1)
theorem case6SourceBlock80KeysPart0Item0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock80RowsPart0Item1 : case6RowOk ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock80RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock80KeysPart0Item1 : decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock80RowsPart0Item2 : case6RowOk ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock80RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock80KeysPart0Item2 : decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock80RowsPart0Item3 : case6RowOk ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock80RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock80KeysPart0Item3 : decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock80RowsPart0 : case6RowsForBlock80Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock80Part0, List.all_cons, List.all_nil, case6SourceBlock80RowsPart0Item0, case6SourceBlock80RowsPart0Item1, case6SourceBlock80RowsPart0Item2, case6SourceBlock80RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock80KeysPart0 :
    case6RowsForBlock80Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock80KeysPart0Item0 (case6BoolAndTrue case6SourceBlock80KeysPart0Item1 (case6BoolAndTrue case6SourceBlock80KeysPart0Item2 (case6BoolAndTrue case6SourceBlock80KeysPart0Item3 rfl))))

theorem case6SourceBlock80RowsPart1Item0 : case6RowOk ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock80RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock80KeysPart1Item0 : decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock80RowsPart1Item1 : case6RowOk ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock80RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock80KeysPart1Item1 : decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock80RowsPart1Item2 : case6RowOk ((80,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((80,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock80RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock80KeysPart1Item2 : decide (((80,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((80,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock80RowsPart1 : case6RowsForBlock80Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock80Part1, List.all_cons, List.all_nil, case6SourceBlock80RowsPart1Item0, case6SourceBlock80RowsPart1Item1, case6SourceBlock80RowsPart1Item2, Bool.true_and]

theorem case6SourceBlock80KeysPart1 :
    case6RowsForBlock80Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((80,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock80KeysPart1Item0 (case6BoolAndTrue case6SourceBlock80KeysPart1Item1 (case6BoolAndTrue case6SourceBlock80KeysPart1Item2 rfl)))

theorem case6SourceBlock80Rows :
    case6RangeCheck case6ActualBlockRowsOK 80 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock80.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock80RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock80RowsPart0 p hp

theorem case6SourceBlock80Keys :
    case6RangeCheck case6ActualBlockKeysOK 80 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock80.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock80KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock80KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock81Enum :
    case6RangeCheck case6RowBlockCheck 81 1 = true :=
  case6BoundedRows_check 81 (by decide +kernel)

private theorem case6SourceBlock81RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 81) case6BEntry118.2) && ((sparseRow (case6LookupBlock case6BlockCache 81) case6BEntry119.2) && (sparseRow (case6LookupBlock case6BlockCache 81) case6BEntry177.2))) = true := by decide +kernel

theorem case6SourceBlock81RowsPart0Item0 : case6RowOk ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock81RowsPart0Item0_batch).1)
theorem case6SourceBlock81KeysPart0Item0 : decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock81RowsPart0Item1 : case6RowOk ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock81RowsPart0Item0_batch).2).1)
theorem case6SourceBlock81KeysPart0Item1 : decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock81RowsPart0Item2 : case6RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock81RowsPart0Item0_batch).2).2)
theorem case6SourceBlock81KeysPart0Item2 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock81RowsPart0 : case6RowsForBlock81Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock81Part0, List.all_cons, List.all_nil, case6SourceBlock81RowsPart0Item0, case6SourceBlock81RowsPart0Item1, case6SourceBlock81RowsPart0Item2, Bool.true_and]

theorem case6SourceBlock81KeysPart0 :
    case6RowsForBlock81Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock81KeysPart0Item0 (case6BoolAndTrue case6SourceBlock81KeysPart0Item1 (case6BoolAndTrue case6SourceBlock81KeysPart0Item2 rfl)))

theorem case6SourceBlock81Rows :
    case6RangeCheck case6ActualBlockRowsOK 81 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock81.all case6RowOk) = true
  exact case6SourceBlock81RowsPart0

theorem case6SourceBlock81Keys :
    case6RangeCheck case6ActualBlockKeysOK 81 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock81.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock81KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock82Enum :
    case6RangeCheck case6RowBlockCheck 82 1 = true :=
  case6BoundedRows_check 82 (by decide +kernel)

private theorem case6SourceBlock82RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 82) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 82) case6BEntry178.2)) = true := by decide +kernel

theorem case6SourceBlock82RowsPart0Item0 : case6RowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock82RowsPart0Item0_batch).1)
theorem case6SourceBlock82KeysPart0Item0 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock82RowsPart0Item1 : case6RowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock82RowsPart0Item0_batch).2)
theorem case6SourceBlock82KeysPart0Item1 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock82RowsPart0 : case6RowsForBlock82Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock82Part0, List.all_cons, List.all_nil, case6SourceBlock82RowsPart0Item0, case6SourceBlock82RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock82KeysPart0 :
    case6RowsForBlock82Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock82KeysPart0Item0 (case6BoolAndTrue case6SourceBlock82KeysPart0Item1 rfl))

theorem case6SourceBlock82Rows :
    case6RangeCheck case6ActualBlockRowsOK 82 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock82.all case6RowOk) = true
  exact case6SourceBlock82RowsPart0

theorem case6SourceBlock82Keys :
    case6RangeCheck case6ActualBlockKeysOK 82 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock82.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock82KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock83Enum :
    case6RangeCheck case6RowBlockCheck 83 1 = true :=
  case6BoundedRows_check 83 (by decide +kernel)

private theorem case6SourceBlock83RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 83) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 83) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 83) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 83) case6BEntry183.2))) = true := by decide +kernel

theorem case6SourceBlock83RowsPart0Item0 : case6RowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock83RowsPart0Item0_batch).1).1)
theorem case6SourceBlock83KeysPart0Item0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock83RowsPart0Item1 : case6RowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock83RowsPart0Item0_batch).1).2)
theorem case6SourceBlock83KeysPart0Item1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock83RowsPart0Item2 : case6RowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock83RowsPart0Item0_batch).2).1)
theorem case6SourceBlock83KeysPart0Item2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock83RowsPart0Item3 : case6RowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock83RowsPart0Item0_batch).2).2)
theorem case6SourceBlock83KeysPart0Item3 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock83RowsPart0 : case6RowsForBlock83Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock83Part0, List.all_cons, List.all_nil, case6SourceBlock83RowsPart0Item0, case6SourceBlock83RowsPart0Item1, case6SourceBlock83RowsPart0Item2, case6SourceBlock83RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock83KeysPart0 :
    case6RowsForBlock83Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock83KeysPart0Item0 (case6BoolAndTrue case6SourceBlock83KeysPart0Item1 (case6BoolAndTrue case6SourceBlock83KeysPart0Item2 (case6BoolAndTrue case6SourceBlock83KeysPart0Item3 rfl))))

theorem case6SourceBlock83Rows :
    case6RangeCheck case6ActualBlockRowsOK 83 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock83.all case6RowOk) = true
  exact case6SourceBlock83RowsPart0

theorem case6SourceBlock83Keys :
    case6RangeCheck case6ActualBlockKeysOK 83 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock83.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock83KeysPart0

end Conjectures.Erdos.P931.FourThree
