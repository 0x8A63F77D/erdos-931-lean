module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock77Enum :
    case6RangeCheck case6RowBlockCheck 77 1 = true := by decide +kernel

theorem case6SourceBlock77RowsPart0Item0 : case6RowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock77KeysPart0Item0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock77RowsPart0Item1 : case6RowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock77KeysPart0Item1 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock77RowsPart0Item2 : case6RowOk ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock77KeysPart0Item2 : decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock77RowsPart0Item3 : case6RowOk ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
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
    (by decide) (by decide +kernel)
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
