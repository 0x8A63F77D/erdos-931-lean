module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock79Enum :
    case6RangeCheck case6RowBlockCheck 79 1 = true := by decide +kernel

theorem case6SourceBlock79RowsPart0Item0 : case6RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart0Item0 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock79RowsPart0Item1 : case6RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart0Item1 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock79RowsPart0Item2 : case6RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart0Item2 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock79RowsPart0Item3 : case6RowOk ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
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
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart1Item0 : decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock79RowsPart1Item1 : case6RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart1Item1 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock79RowsPart1Item2 : case6RowOk ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart1Item2 : decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock79RowsPart1Item3 : case6RowOk ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart1Item3 : decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock79RowsPart1 : case6RowsForBlock79Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock79Part1, List.all_cons, List.all_nil, case6SourceBlock79RowsPart1Item0, case6SourceBlock79RowsPart1Item1, case6SourceBlock79RowsPart1Item2, case6SourceBlock79RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock79KeysPart1 :
    case6RowsForBlock79Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock79KeysPart1Item0 (case6BoolAndTrue case6SourceBlock79KeysPart1Item1 (case6BoolAndTrue case6SourceBlock79KeysPart1Item2 (case6BoolAndTrue case6SourceBlock79KeysPart1Item3 rfl))))

theorem case6SourceBlock79RowsPart2Item0 : case6RowOk ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart2Item0 : decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock79RowsPart2Item1 : case6RowOk ((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (by decide +kernel)
theorem case6SourceBlock79KeysPart2Item1 : decide (((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((79,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock79RowsPart2Item2 : case6RowOk ((79,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((79,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (by decide +kernel)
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
