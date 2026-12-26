module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock63Enum :
    case6RangeCheck case6RowBlockCheck 63 1 = true := by decide +kernel

theorem case6SourceBlock63RowsPart0Item0 : case6RowOk ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart0Item0 : decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock63RowsPart0Item1 : case6RowOk ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart0Item1 : decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock63RowsPart0Item2 : case6RowOk ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart0Item2 : decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock63RowsPart0Item3 : case6RowOk ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart0Item3 : decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock63RowsPart0 : case6RowsForBlock63Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part0, List.all_cons, List.all_nil, case6SourceBlock63RowsPart0Item0, case6SourceBlock63RowsPart0Item1, case6SourceBlock63RowsPart0Item2, case6SourceBlock63RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart0 :
    case6RowsForBlock63Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart0Item0 (case6BoolAndTrue case6SourceBlock63KeysPart0Item1 (case6BoolAndTrue case6SourceBlock63KeysPart0Item2 (case6BoolAndTrue case6SourceBlock63KeysPart0Item3 rfl))))

theorem case6SourceBlock63RowsPart1Item0 : case6RowOk ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart1Item0 : decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock63RowsPart1Item1 : case6RowOk ((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart1Item1 : decide (((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock63RowsPart1Item2 : case6RowOk ((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart1Item2 : decide (((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock63RowsPart1Item3 : case6RowOk ((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart1Item3 : decide (((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock63RowsPart1 : case6RowsForBlock63Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part1, List.all_cons, List.all_nil, case6SourceBlock63RowsPart1Item0, case6SourceBlock63RowsPart1Item1, case6SourceBlock63RowsPart1Item2, case6SourceBlock63RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart1 :
    case6RowsForBlock63Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart1Item0 (case6BoolAndTrue case6SourceBlock63KeysPart1Item1 (case6BoolAndTrue case6SourceBlock63KeysPart1Item2 (case6BoolAndTrue case6SourceBlock63KeysPart1Item3 rfl))))

theorem case6SourceBlock63RowsPart2Item0 : case6RowOk ((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart2Item0 : decide (((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock63RowsPart2Item1 : case6RowOk ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart2Item1 : decide (((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock63RowsPart2Item2 : case6RowOk ((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart2Item2 : decide (((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock63RowsPart2Item3 : case6RowOk ((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart2Item3 : decide (((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock63RowsPart2 : case6RowsForBlock63Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part2, List.all_cons, List.all_nil, case6SourceBlock63RowsPart2Item0, case6SourceBlock63RowsPart2Item1, case6SourceBlock63RowsPart2Item2, case6SourceBlock63RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart2 :
    case6RowsForBlock63Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart2Item0 (case6BoolAndTrue case6SourceBlock63KeysPart2Item1 (case6BoolAndTrue case6SourceBlock63KeysPart2Item2 (case6BoolAndTrue case6SourceBlock63KeysPart2Item3 rfl))))

theorem case6SourceBlock63RowsPart3Item0 : case6RowOk ((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart3Item0 : decide (((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock63RowsPart3Item1 : case6RowOk ((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart3Item1 : decide (((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock63RowsPart3Item2 : case6RowOk ((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart3Item2 : decide (((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock63RowsPart3Item3 : case6RowOk ((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart3Item3 : decide (((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock63RowsPart3 : case6RowsForBlock63Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part3, List.all_cons, List.all_nil, case6SourceBlock63RowsPart3Item0, case6SourceBlock63RowsPart3Item1, case6SourceBlock63RowsPart3Item2, case6SourceBlock63RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart3 :
    case6RowsForBlock63Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart3Item0 (case6BoolAndTrue case6SourceBlock63KeysPart3Item1 (case6BoolAndTrue case6SourceBlock63KeysPart3Item2 (case6BoolAndTrue case6SourceBlock63KeysPart3Item3 rfl))))

theorem case6SourceBlock63RowsPart4Item0 : case6RowOk ((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart4Item0 : decide (((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock63RowsPart4Item1 : case6RowOk ((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart4Item1 : decide (((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock63RowsPart4Item2 : case6RowOk ((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart4Item2 : decide (((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock63RowsPart4Item3 : case6RowOk ((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart4Item3 : decide (((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock63RowsPart4 : case6RowsForBlock63Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part4, List.all_cons, List.all_nil, case6SourceBlock63RowsPart4Item0, case6SourceBlock63RowsPart4Item1, case6SourceBlock63RowsPart4Item2, case6SourceBlock63RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart4 :
    case6RowsForBlock63Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart4Item0 (case6BoolAndTrue case6SourceBlock63KeysPart4Item1 (case6BoolAndTrue case6SourceBlock63KeysPart4Item2 (case6BoolAndTrue case6SourceBlock63KeysPart4Item3 rfl))))

theorem case6SourceBlock63RowsPart5Item0 : case6RowOk ((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart5Item0 : decide (((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock63RowsPart5Item1 : case6RowOk ((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (by decide +kernel)
theorem case6SourceBlock63KeysPart5Item1 : decide (((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock63RowsPart5 : case6RowsForBlock63Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part5, List.all_cons, List.all_nil, case6SourceBlock63RowsPart5Item0, case6SourceBlock63RowsPart5Item1, Bool.true_and]

theorem case6SourceBlock63KeysPart5 :
    case6RowsForBlock63Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart5Item0 (case6BoolAndTrue case6SourceBlock63KeysPart5Item1 rfl))

theorem case6SourceBlock63Rows :
    case6RangeCheck case6ActualBlockRowsOK 63 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock63.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock63 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock63RowsPart0 p hp

theorem case6SourceBlock63Keys :
    case6RangeCheck case6ActualBlockKeysOK 63 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock63.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock63 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock63KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
