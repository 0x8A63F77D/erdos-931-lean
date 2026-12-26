module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock25Enum :
    case6RangeCheck case6RowBlockCheck 25 1 = true := by decide +kernel

theorem case6SourceBlock25RowsPart0Item0 : case6RowOk ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart0Item0 : decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock25RowsPart0Item1 : case6RowOk ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart0Item1 : decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock25RowsPart0Item2 : case6RowOk ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart0Item2 : decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock25RowsPart0Item3 : case6RowOk ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart0Item3 : decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock25RowsPart0 : case6RowsForBlock25Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock25Part0, List.all_cons, List.all_nil, case6SourceBlock25RowsPart0Item0, case6SourceBlock25RowsPart0Item1, case6SourceBlock25RowsPart0Item2, case6SourceBlock25RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock25KeysPart0 :
    case6RowsForBlock25Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock25KeysPart0Item0 (case6BoolAndTrue case6SourceBlock25KeysPart0Item1 (case6BoolAndTrue case6SourceBlock25KeysPart0Item2 (case6BoolAndTrue case6SourceBlock25KeysPart0Item3 rfl))))

theorem case6SourceBlock25RowsPart1Item0 : case6RowOk ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart1Item0 : decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock25RowsPart1Item1 : case6RowOk ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart1Item1 : decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock25RowsPart1Item2 : case6RowOk ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart1Item2 : decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock25RowsPart1Item3 : case6RowOk ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart1Item3 : decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock25RowsPart1 : case6RowsForBlock25Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock25Part1, List.all_cons, List.all_nil, case6SourceBlock25RowsPart1Item0, case6SourceBlock25RowsPart1Item1, case6SourceBlock25RowsPart1Item2, case6SourceBlock25RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock25KeysPart1 :
    case6RowsForBlock25Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock25KeysPart1Item0 (case6BoolAndTrue case6SourceBlock25KeysPart1Item1 (case6BoolAndTrue case6SourceBlock25KeysPart1Item2 (case6BoolAndTrue case6SourceBlock25KeysPart1Item3 rfl))))

theorem case6SourceBlock25RowsPart2Item0 : case6RowOk ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart2Item0 : decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock25RowsPart2Item1 : case6RowOk ((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart2Item1 : decide (((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock25RowsPart2Item2 : case6RowOk ((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart2Item2 : decide (((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock25RowsPart2Item3 : case6RowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock25KeysPart2Item3 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock25RowsPart2 : case6RowsForBlock25Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock25Part2, List.all_cons, List.all_nil, case6SourceBlock25RowsPart2Item0, case6SourceBlock25RowsPart2Item1, case6SourceBlock25RowsPart2Item2, case6SourceBlock25RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock25KeysPart2 :
    case6RowsForBlock25Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock25KeysPart2Item0 (case6BoolAndTrue case6SourceBlock25KeysPart2Item1 (case6BoolAndTrue case6SourceBlock25KeysPart2Item2 (case6BoolAndTrue case6SourceBlock25KeysPart2Item3 rfl))))

theorem case6SourceBlock25Rows :
    case6RangeCheck case6ActualBlockRowsOK 25 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock25.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock25RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock25RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock25RowsPart0 p hp

theorem case6SourceBlock25Keys :
    case6RangeCheck case6ActualBlockKeysOK 25 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock25.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock25KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock25KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock25KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
