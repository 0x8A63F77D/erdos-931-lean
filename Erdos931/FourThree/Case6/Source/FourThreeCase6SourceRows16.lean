module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock16Enum :
    case6RangeCheck case6RowBlockCheck 16 1 = true := by decide +kernel

theorem case6SourceBlock16RowsPart0Item0 : case6RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart0Item0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock16RowsPart0Item1 : case6RowOk ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart0Item1 : decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock16RowsPart0Item2 : case6RowOk ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart0Item2 : decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock16RowsPart0Item3 : case6RowOk ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart0Item3 : decide (((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock16RowsPart0 : case6RowsForBlock16Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part0, List.all_cons, List.all_nil, case6SourceBlock16RowsPart0Item0, case6SourceBlock16RowsPart0Item1, case6SourceBlock16RowsPart0Item2, case6SourceBlock16RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock16KeysPart0 :
    case6RowsForBlock16Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart0Item0 (case6BoolAndTrue case6SourceBlock16KeysPart0Item1 (case6BoolAndTrue case6SourceBlock16KeysPart0Item2 (case6BoolAndTrue case6SourceBlock16KeysPart0Item3 rfl))))

theorem case6SourceBlock16RowsPart1Item0 : case6RowOk ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart1Item0 : decide (((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock16RowsPart1Item1 : case6RowOk ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart1Item1 : decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock16RowsPart1Item2 : case6RowOk ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart1Item2 : decide (((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock16RowsPart1Item3 : case6RowOk ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart1Item3 : decide (((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock16RowsPart1 : case6RowsForBlock16Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part1, List.all_cons, List.all_nil, case6SourceBlock16RowsPart1Item0, case6SourceBlock16RowsPart1Item1, case6SourceBlock16RowsPart1Item2, case6SourceBlock16RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock16KeysPart1 :
    case6RowsForBlock16Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart1Item0 (case6BoolAndTrue case6SourceBlock16KeysPart1Item1 (case6BoolAndTrue case6SourceBlock16KeysPart1Item2 (case6BoolAndTrue case6SourceBlock16KeysPart1Item3 rfl))))

theorem case6SourceBlock16RowsPart2Item0 : case6RowOk ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart2Item0 : decide (((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock16RowsPart2Item1 : case6RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart2Item1 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock16RowsPart2Item2 : case6RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart2Item2 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock16RowsPart2Item3 : case6RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart2Item3 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock16RowsPart2 : case6RowsForBlock16Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part2, List.all_cons, List.all_nil, case6SourceBlock16RowsPart2Item0, case6SourceBlock16RowsPart2Item1, case6SourceBlock16RowsPart2Item2, case6SourceBlock16RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock16KeysPart2 :
    case6RowsForBlock16Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart2Item0 (case6BoolAndTrue case6SourceBlock16KeysPart2Item1 (case6BoolAndTrue case6SourceBlock16KeysPart2Item2 (case6BoolAndTrue case6SourceBlock16KeysPart2Item3 rfl))))

theorem case6SourceBlock16RowsPart3Item0 : case6RowOk ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart3Item0 : decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock16RowsPart3Item1 : case6RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart3Item1 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock16RowsPart3Item2 : case6RowOk ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock16KeysPart3Item2 : decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock16RowsPart3 : case6RowsForBlock16Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part3, List.all_cons, List.all_nil, case6SourceBlock16RowsPart3Item0, case6SourceBlock16RowsPart3Item1, case6SourceBlock16RowsPart3Item2, Bool.true_and]

theorem case6SourceBlock16KeysPart3 :
    case6RowsForBlock16Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart3Item0 (case6BoolAndTrue case6SourceBlock16KeysPart3Item1 (case6BoolAndTrue case6SourceBlock16KeysPart3Item2 rfl)))

theorem case6SourceBlock16Rows :
    case6RangeCheck case6ActualBlockRowsOK 16 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock16.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock16RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock16RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock16RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock16RowsPart0 p hp

theorem case6SourceBlock16Keys :
    case6RangeCheck case6ActualBlockKeysOK 16 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock16.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock16KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock16KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock16KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock16KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
