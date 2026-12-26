module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock59Enum :
    case6RangeCheck case6RowBlockCheck 59 1 = true := by decide +kernel

theorem case6SourceBlock59RowsPart0Item0 : case6RowOk ((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart0Item0 : decide (((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock59RowsPart0Item1 : case6RowOk ((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart0Item1 : decide (((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock59RowsPart0Item2 : case6RowOk ((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart0Item2 : decide (((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock59RowsPart0Item3 : case6RowOk ((59,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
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
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart1Item0 : decide (((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock59RowsPart1Item1 : case6RowOk ((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart1Item1 : decide (((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock59RowsPart1Item2 : case6RowOk ((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart1Item2 : decide (((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock59RowsPart1Item3 : case6RowOk ((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart1Item3 : decide (((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock59RowsPart1 : case6RowsForBlock59Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part1, List.all_cons, List.all_nil, case6SourceBlock59RowsPart1Item0, case6SourceBlock59RowsPart1Item1, case6SourceBlock59RowsPart1Item2, case6SourceBlock59RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart1 :
    case6RowsForBlock59Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart1Item0 (case6BoolAndTrue case6SourceBlock59KeysPart1Item1 (case6BoolAndTrue case6SourceBlock59KeysPart1Item2 (case6BoolAndTrue case6SourceBlock59KeysPart1Item3 rfl))))

theorem case6SourceBlock59RowsPart2Item0 : case6RowOk ((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart2Item0 : decide (((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock59RowsPart2Item1 : case6RowOk ((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart2Item1 : decide (((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203 (by decide))

theorem case6SourceBlock59RowsPart2Item2 : case6RowOk ((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart2Item2 : decide (((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock59RowsPart2Item3 : case6RowOk ((59,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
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
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart3Item0 : decide (((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock59RowsPart3Item1 : case6RowOk ((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart3Item1 : decide (((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock59RowsPart3Item2 : case6RowOk ((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart3Item2 : decide (((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock59RowsPart3Item3 : case6RowOk ((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart3Item3 : decide (((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock59RowsPart3 : case6RowsForBlock59Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part3, List.all_cons, List.all_nil, case6SourceBlock59RowsPart3Item0, case6SourceBlock59RowsPart3Item1, case6SourceBlock59RowsPart3Item2, case6SourceBlock59RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart3 :
    case6RowsForBlock59Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart3Item0 (case6BoolAndTrue case6SourceBlock59KeysPart3Item1 (case6BoolAndTrue case6SourceBlock59KeysPart3Item2 (case6BoolAndTrue case6SourceBlock59KeysPart3Item3 rfl))))

theorem case6SourceBlock59RowsPart4Item0 : case6RowOk ((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart4Item0 : decide (((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204 (by decide))

theorem case6SourceBlock59RowsPart4Item1 : case6RowOk ((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart4Item1 : decide (((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock59RowsPart4Item2 : case6RowOk ((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart4Item2 : decide (((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock59RowsPart4Item3 : case6RowOk ((59,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (by decide +kernel)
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
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart5Item0 : decide (((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock59RowsPart5Item1 : case6RowOk ((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart5Item1 : decide (((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205 (by decide))

theorem case6SourceBlock59RowsPart5Item2 : case6RowOk ((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart5Item2 : decide (((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock59RowsPart5Item3 : case6RowOk ((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart5Item3 : decide (((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock59RowsPart5 : case6RowsForBlock59Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part5, List.all_cons, List.all_nil, case6SourceBlock59RowsPart5Item0, case6SourceBlock59RowsPart5Item1, case6SourceBlock59RowsPart5Item2, case6SourceBlock59RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart5 :
    case6RowsForBlock59Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart5Item0 (case6BoolAndTrue case6SourceBlock59KeysPart5Item1 (case6BoolAndTrue case6SourceBlock59KeysPart5Item2 (case6BoolAndTrue case6SourceBlock59KeysPart5Item3 rfl))))

theorem case6SourceBlock59RowsPart6Item0 : case6RowOk ((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart6Item0 : decide (((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206 (by decide))

theorem case6SourceBlock59RowsPart6Item1 : case6RowOk ((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart6Item1 : decide (((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207 (by decide))

theorem case6SourceBlock59RowsPart6Item2 : case6RowOk ((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart6Item2 : decide (((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock59RowsPart6Item3 : case6RowOk ((59,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (by decide +kernel)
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
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart7Item0 : decide (((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock59RowsPart7Item1 : case6RowOk ((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart7Item1 : decide (((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock59RowsPart7Item2 : case6RowOk ((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart7Item2 : decide (((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209 (by decide))

theorem case6SourceBlock59RowsPart7Item3 : case6RowOk ((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart7Item3 : decide (((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221 (by decide))

theorem case6SourceBlock59RowsPart7 : case6RowsForBlock59Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part7, List.all_cons, List.all_nil, case6SourceBlock59RowsPart7Item0, case6SourceBlock59RowsPart7Item1, case6SourceBlock59RowsPart7Item2, case6SourceBlock59RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart7 :
    case6RowsForBlock59Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart7Item0 (case6BoolAndTrue case6SourceBlock59KeysPart7Item1 (case6BoolAndTrue case6SourceBlock59KeysPart7Item2 (case6BoolAndTrue case6SourceBlock59KeysPart7Item3 rfl))))

theorem case6SourceBlock59RowsPart8Item0 : case6RowOk ((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart8Item0 : decide (((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock59RowsPart8Item1 : case6RowOk ((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart8Item1 : decide (((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock59RowsPart8Item2 : case6RowOk ((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart8Item2 : decide (((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211 (by decide))

theorem case6SourceBlock59RowsPart8Item3 : case6RowOk ((59,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry223 case6BEntryMem223
    (by decide) (by decide +kernel)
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
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart9Item0 : decide (((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212 (by decide))

theorem case6SourceBlock59RowsPart9Item1 : case6RowOk ((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart9Item1 : decide (((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225 (by decide))

theorem case6SourceBlock59RowsPart9Item2 : case6RowOk ((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart9Item2 : decide (((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213 (by decide))

theorem case6SourceBlock59RowsPart9Item3 : case6RowOk ((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart9Item3 : decide (((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228 (by decide))

theorem case6SourceBlock59RowsPart9 : case6RowsForBlock59Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock59Part9, List.all_cons, List.all_nil, case6SourceBlock59RowsPart9Item0, case6SourceBlock59RowsPart9Item1, case6SourceBlock59RowsPart9Item2, case6SourceBlock59RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock59KeysPart9 :
    case6RowsForBlock59Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((59,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock59KeysPart9Item0 (case6BoolAndTrue case6SourceBlock59KeysPart9Item1 (case6BoolAndTrue case6SourceBlock59KeysPart9Item2 (case6BoolAndTrue case6SourceBlock59KeysPart9Item3 rfl))))

theorem case6SourceBlock59RowsPart10Item0 : case6RowOk ((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart10Item0 : decide (((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229 (by decide))

theorem case6SourceBlock59RowsPart10Item1 : case6RowOk ((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart10Item1 : decide (((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231 (by decide))

theorem case6SourceBlock59RowsPart10Item2 : case6RowOk ((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (by decide +kernel)
theorem case6SourceBlock59KeysPart10Item2 : decide (((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((59,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock59RowsPart10Item3 : case6RowOk ((59,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((59,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202
    (by decide) (by decide +kernel)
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
