module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock18Enum :
    case6RangeCheck case6RowBlockCheck 18 1 = true := by decide +kernel

theorem case6SourceBlock18RowsPart0Item0 : case6RowOk ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart0Item0 : decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock18RowsPart0Item1 : case6RowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart0Item1 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock18RowsPart0Item2 : case6RowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart0Item2 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock18RowsPart0Item3 : case6RowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart0Item3 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock18RowsPart0 : case6RowsForBlock18Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part0, List.all_cons, List.all_nil, case6SourceBlock18RowsPart0Item0, case6SourceBlock18RowsPart0Item1, case6SourceBlock18RowsPart0Item2, case6SourceBlock18RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock18KeysPart0 :
    case6RowsForBlock18Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart0Item0 (case6BoolAndTrue case6SourceBlock18KeysPart0Item1 (case6BoolAndTrue case6SourceBlock18KeysPart0Item2 (case6BoolAndTrue case6SourceBlock18KeysPart0Item3 rfl))))

theorem case6SourceBlock18RowsPart1Item0 : case6RowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart1Item0 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock18RowsPart1Item1 : case6RowOk ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart1Item1 : decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock18RowsPart1Item2 : case6RowOk ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart1Item2 : decide (((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock18RowsPart1Item3 : case6RowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart1Item3 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock18RowsPart1 : case6RowsForBlock18Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part1, List.all_cons, List.all_nil, case6SourceBlock18RowsPart1Item0, case6SourceBlock18RowsPart1Item1, case6SourceBlock18RowsPart1Item2, case6SourceBlock18RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock18KeysPart1 :
    case6RowsForBlock18Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart1Item0 (case6BoolAndTrue case6SourceBlock18KeysPart1Item1 (case6BoolAndTrue case6SourceBlock18KeysPart1Item2 (case6BoolAndTrue case6SourceBlock18KeysPart1Item3 rfl))))

theorem case6SourceBlock18RowsPart2Item0 : case6RowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart2Item0 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock18RowsPart2Item1 : case6RowOk ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart2Item1 : decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock18RowsPart2Item2 : case6RowOk ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart2Item2 : decide (((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock18RowsPart2Item3 : case6RowOk ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart2Item3 : decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock18RowsPart2 : case6RowsForBlock18Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part2, List.all_cons, List.all_nil, case6SourceBlock18RowsPart2Item0, case6SourceBlock18RowsPart2Item1, case6SourceBlock18RowsPart2Item2, case6SourceBlock18RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock18KeysPart2 :
    case6RowsForBlock18Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart2Item0 (case6BoolAndTrue case6SourceBlock18KeysPart2Item1 (case6BoolAndTrue case6SourceBlock18KeysPart2Item2 (case6BoolAndTrue case6SourceBlock18KeysPart2Item3 rfl))))

theorem case6SourceBlock18RowsPart3Item0 : case6RowOk ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart3Item0 : decide (((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock18RowsPart3Item1 : case6RowOk ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart3Item1 : decide (((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock18RowsPart3Item2 : case6RowOk ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (by decide +kernel)
theorem case6SourceBlock18KeysPart3Item2 : decide (((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock18RowsPart3 : case6RowsForBlock18Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part3, List.all_cons, List.all_nil, case6SourceBlock18RowsPart3Item0, case6SourceBlock18RowsPart3Item1, case6SourceBlock18RowsPart3Item2, Bool.true_and]

theorem case6SourceBlock18KeysPart3 :
    case6RowsForBlock18Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart3Item0 (case6BoolAndTrue case6SourceBlock18KeysPart3Item1 (case6BoolAndTrue case6SourceBlock18KeysPart3Item2 rfl)))

theorem case6SourceBlock18Rows :
    case6RangeCheck case6ActualBlockRowsOK 18 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock18.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock18RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock18RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock18RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock18RowsPart0 p hp

theorem case6SourceBlock18Keys :
    case6RangeCheck case6ActualBlockKeysOK 18 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock18.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock18KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock18KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock18KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock18KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
