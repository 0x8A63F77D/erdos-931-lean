module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock54Enum :
    case6RangeCheck case6RowBlockCheck 54 1 = true := by decide +kernel

theorem case6SourceBlock54RowsPart0Item0 : case6RowOk ((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart0Item0 : decide (((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock54RowsPart0Item1 : case6RowOk ((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart0Item1 : decide (((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock54RowsPart0Item2 : case6RowOk ((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart0Item2 : decide (((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock54RowsPart0Item3 : case6RowOk ((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart0Item3 : decide (((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock54RowsPart0 : case6RowsForBlock54Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part0, List.all_cons, List.all_nil, case6SourceBlock54RowsPart0Item0, case6SourceBlock54RowsPart0Item1, case6SourceBlock54RowsPart0Item2, case6SourceBlock54RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart0 :
    case6RowsForBlock54Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart0Item0 (case6BoolAndTrue case6SourceBlock54KeysPart0Item1 (case6BoolAndTrue case6SourceBlock54KeysPart0Item2 (case6BoolAndTrue case6SourceBlock54KeysPart0Item3 rfl))))

theorem case6SourceBlock54RowsPart1Item0 : case6RowOk ((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart1Item0 : decide (((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock54RowsPart1Item1 : case6RowOk ((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart1Item1 : decide (((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock54RowsPart1Item2 : case6RowOk ((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart1Item2 : decide (((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock54RowsPart1Item3 : case6RowOk ((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart1Item3 : decide (((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock54RowsPart1 : case6RowsForBlock54Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part1, List.all_cons, List.all_nil, case6SourceBlock54RowsPart1Item0, case6SourceBlock54RowsPart1Item1, case6SourceBlock54RowsPart1Item2, case6SourceBlock54RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart1 :
    case6RowsForBlock54Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart1Item0 (case6BoolAndTrue case6SourceBlock54KeysPart1Item1 (case6BoolAndTrue case6SourceBlock54KeysPart1Item2 (case6BoolAndTrue case6SourceBlock54KeysPart1Item3 rfl))))

theorem case6SourceBlock54RowsPart2Item0 : case6RowOk ((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart2Item0 : decide (((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock54RowsPart2Item1 : case6RowOk ((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart2Item1 : decide (((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock54RowsPart2Item2 : case6RowOk ((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart2Item2 : decide (((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203 (by decide))

theorem case6SourceBlock54RowsPart2Item3 : case6RowOk ((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry216 case6BEntryMem216
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart2Item3 : decide (((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry216 case6BEntryMem216 (by decide))

theorem case6SourceBlock54RowsPart2 : case6RowsForBlock54Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part2, List.all_cons, List.all_nil, case6SourceBlock54RowsPart2Item0, case6SourceBlock54RowsPart2Item1, case6SourceBlock54RowsPart2Item2, case6SourceBlock54RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart2 :
    case6RowsForBlock54Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart2Item0 (case6BoolAndTrue case6SourceBlock54KeysPart2Item1 (case6BoolAndTrue case6SourceBlock54KeysPart2Item2 (case6BoolAndTrue case6SourceBlock54KeysPart2Item3 rfl))))

theorem case6SourceBlock54RowsPart3Item0 : case6RowOk ((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart3Item0 : decide (((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock54RowsPart3Item1 : case6RowOk ((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart3Item1 : decide (((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock54RowsPart3Item2 : case6RowOk ((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart3Item2 : decide (((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock54RowsPart3Item3 : case6RowOk ((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart3Item3 : decide (((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock54RowsPart3 : case6RowsForBlock54Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part3, List.all_cons, List.all_nil, case6SourceBlock54RowsPart3Item0, case6SourceBlock54RowsPart3Item1, case6SourceBlock54RowsPart3Item2, case6SourceBlock54RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart3 :
    case6RowsForBlock54Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart3Item0 (case6BoolAndTrue case6SourceBlock54KeysPart3Item1 (case6BoolAndTrue case6SourceBlock54KeysPart3Item2 (case6BoolAndTrue case6SourceBlock54KeysPart3Item3 rfl))))

theorem case6SourceBlock54RowsPart4Item0 : case6RowOk ((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart4Item0 : decide (((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock54RowsPart4Item1 : case6RowOk ((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart4Item1 : decide (((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock54RowsPart4Item2 : case6RowOk ((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart4Item2 : decide (((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204 (by decide))

theorem case6SourceBlock54RowsPart4Item3 : case6RowOk ((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry217 case6BEntryMem217
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart4Item3 : decide (((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry217 case6BEntryMem217 (by decide))

theorem case6SourceBlock54RowsPart4 : case6RowsForBlock54Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part4, List.all_cons, List.all_nil, case6SourceBlock54RowsPart4Item0, case6SourceBlock54RowsPart4Item1, case6SourceBlock54RowsPart4Item2, case6SourceBlock54RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart4 :
    case6RowsForBlock54Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart4Item0 (case6BoolAndTrue case6SourceBlock54KeysPart4Item1 (case6BoolAndTrue case6SourceBlock54KeysPart4Item2 (case6BoolAndTrue case6SourceBlock54KeysPart4Item3 rfl))))

theorem case6SourceBlock54RowsPart5Item0 : case6RowOk ((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart5Item0 : decide (((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock54RowsPart5Item1 : case6RowOk ((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart5Item1 : decide (((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock54RowsPart5Item2 : case6RowOk ((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart5Item2 : decide (((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock54RowsPart5Item3 : case6RowOk ((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart5Item3 : decide (((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock54RowsPart5 : case6RowsForBlock54Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part5, List.all_cons, List.all_nil, case6SourceBlock54RowsPart5Item0, case6SourceBlock54RowsPart5Item1, case6SourceBlock54RowsPart5Item2, case6SourceBlock54RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart5 :
    case6RowsForBlock54Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart5Item0 (case6BoolAndTrue case6SourceBlock54KeysPart5Item1 (case6BoolAndTrue case6SourceBlock54KeysPart5Item2 (case6BoolAndTrue case6SourceBlock54KeysPart5Item3 rfl))))

theorem case6SourceBlock54RowsPart6Item0 : case6RowOk ((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart6Item0 : decide (((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205 (by decide))

theorem case6SourceBlock54RowsPart6Item1 : case6RowOk ((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry218 case6BEntryMem218
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart6Item1 : decide (((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry218 case6BEntryMem218 (by decide))

theorem case6SourceBlock54RowsPart6Item2 : case6RowOk ((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart6Item2 : decide (((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock54RowsPart6Item3 : case6RowOk ((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart6Item3 : decide (((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock54RowsPart6 : case6RowsForBlock54Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part6, List.all_cons, List.all_nil, case6SourceBlock54RowsPart6Item0, case6SourceBlock54RowsPart6Item1, case6SourceBlock54RowsPart6Item2, case6SourceBlock54RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart6 :
    case6RowsForBlock54Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart6Item0 (case6BoolAndTrue case6SourceBlock54KeysPart6Item1 (case6BoolAndTrue case6SourceBlock54KeysPart6Item2 (case6BoolAndTrue case6SourceBlock54KeysPart6Item3 rfl))))

theorem case6SourceBlock54RowsPart7Item0 : case6RowOk ((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart7Item0 : decide (((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206 (by decide))

theorem case6SourceBlock54RowsPart7Item1 : case6RowOk ((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry219 case6BEntryMem219
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart7Item1 : decide (((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry219 case6BEntryMem219 (by decide))

theorem case6SourceBlock54RowsPart7Item2 : case6RowOk ((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart7Item2 : decide (((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207 (by decide))

theorem case6SourceBlock54RowsPart7Item3 : case6RowOk ((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry220 case6BEntryMem220
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart7Item3 : decide (((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry220 case6BEntryMem220 (by decide))

theorem case6SourceBlock54RowsPart7 : case6RowsForBlock54Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part7, List.all_cons, List.all_nil, case6SourceBlock54RowsPart7Item0, case6SourceBlock54RowsPart7Item1, case6SourceBlock54RowsPart7Item2, case6SourceBlock54RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart7 :
    case6RowsForBlock54Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart7Item0 (case6BoolAndTrue case6SourceBlock54KeysPart7Item1 (case6BoolAndTrue case6SourceBlock54KeysPart7Item2 (case6BoolAndTrue case6SourceBlock54KeysPart7Item3 rfl))))

theorem case6SourceBlock54RowsPart8Item0 : case6RowOk ((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart8Item0 : decide (((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock54RowsPart8Item1 : case6RowOk ((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart8Item1 : decide (((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock54RowsPart8Item2 : case6RowOk ((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart8Item2 : decide (((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock54RowsPart8Item3 : case6RowOk ((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart8Item3 : decide (((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock54RowsPart8 : case6RowsForBlock54Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part8, List.all_cons, List.all_nil, case6SourceBlock54RowsPart8Item0, case6SourceBlock54RowsPart8Item1, case6SourceBlock54RowsPart8Item2, case6SourceBlock54RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart8 :
    case6RowsForBlock54Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart8Item0 (case6BoolAndTrue case6SourceBlock54KeysPart8Item1 (case6BoolAndTrue case6SourceBlock54KeysPart8Item2 (case6BoolAndTrue case6SourceBlock54KeysPart8Item3 rfl))))

theorem case6SourceBlock54RowsPart9Item0 : case6RowOk ((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart9Item0 : decide (((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209 (by decide))

theorem case6SourceBlock54RowsPart9Item1 : case6RowOk ((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart9Item1 : decide (((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry221 case6BEntryMem221 (by decide))

theorem case6SourceBlock54RowsPart9Item2 : case6RowOk ((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry222 case6BEntryMem222
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart9Item2 : decide (((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry222 case6BEntryMem222 (by decide))

theorem case6SourceBlock54RowsPart9Item3 : case6RowOk ((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart9Item3 : decide (((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock54RowsPart9 : case6RowsForBlock54Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part9, List.all_cons, List.all_nil, case6SourceBlock54RowsPart9Item0, case6SourceBlock54RowsPart9Item1, case6SourceBlock54RowsPart9Item2, case6SourceBlock54RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart9 :
    case6RowsForBlock54Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart9Item0 (case6BoolAndTrue case6SourceBlock54KeysPart9Item1 (case6BoolAndTrue case6SourceBlock54KeysPart9Item2 (case6BoolAndTrue case6SourceBlock54KeysPart9Item3 rfl))))

theorem case6SourceBlock54RowsPart10Item0 : case6RowOk ((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart10Item0 : decide (((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock54RowsPart10Item1 : case6RowOk ((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart10Item1 : decide (((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211 (by decide))

theorem case6SourceBlock54RowsPart10Item2 : case6RowOk ((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry223 case6BEntryMem223
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart10Item2 : decide (((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry223 case6BEntryMem223 (by decide))

theorem case6SourceBlock54RowsPart10Item3 : case6RowOk ((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry224 case6BEntryMem224
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart10Item3 : decide (((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry224 case6BEntryMem224 (by decide))

theorem case6SourceBlock54RowsPart10 : case6RowsForBlock54Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part10, List.all_cons, List.all_nil, case6SourceBlock54RowsPart10Item0, case6SourceBlock54RowsPart10Item1, case6SourceBlock54RowsPart10Item2, case6SourceBlock54RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart10 :
    case6RowsForBlock54Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart10Item0 (case6BoolAndTrue case6SourceBlock54KeysPart10Item1 (case6BoolAndTrue case6SourceBlock54KeysPart10Item2 (case6BoolAndTrue case6SourceBlock54KeysPart10Item3 rfl))))

theorem case6SourceBlock54RowsPart11Item0 : case6RowOk ((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart11Item0 : decide (((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212 (by decide))

theorem case6SourceBlock54RowsPart11Item1 : case6RowOk ((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart11Item1 : decide (((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry225 case6BEntryMem225 (by decide))

theorem case6SourceBlock54RowsPart11Item2 : case6RowOk ((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry226 case6BEntryMem226
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart11Item2 : decide (((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry226 case6BEntryMem226 (by decide))

theorem case6SourceBlock54RowsPart11Item3 : case6RowOk ((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry227 case6BEntryMem227
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart11Item3 : decide (((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry227 case6BEntryMem227 (by decide))

theorem case6SourceBlock54RowsPart11 : case6RowsForBlock54Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part11, List.all_cons, List.all_nil, case6SourceBlock54RowsPart11Item0, case6SourceBlock54RowsPart11Item1, case6SourceBlock54RowsPart11Item2, case6SourceBlock54RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart11 :
    case6RowsForBlock54Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart11Item0 (case6BoolAndTrue case6SourceBlock54KeysPart11Item1 (case6BoolAndTrue case6SourceBlock54KeysPart11Item2 (case6BoolAndTrue case6SourceBlock54KeysPart11Item3 rfl))))

theorem case6SourceBlock54RowsPart12Item0 : case6RowOk ((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart12Item0 : decide (((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213 (by decide))

theorem case6SourceBlock54RowsPart12Item1 : case6RowOk ((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart12Item1 : decide (((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228 (by decide))

theorem case6SourceBlock54RowsPart12Item2 : case6RowOk ((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart12Item2 : decide (((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry229 case6BEntryMem229 (by decide))

theorem case6SourceBlock54RowsPart12Item3 : case6RowOk ((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry230 case6BEntryMem230
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart12Item3 : decide (((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry230 case6BEntryMem230 (by decide))

theorem case6SourceBlock54RowsPart12 : case6RowsForBlock54Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part12, List.all_cons, List.all_nil, case6SourceBlock54RowsPart12Item0, case6SourceBlock54RowsPart12Item1, case6SourceBlock54RowsPart12Item2, case6SourceBlock54RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart12 :
    case6RowsForBlock54Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart12Item0 (case6BoolAndTrue case6SourceBlock54KeysPart12Item1 (case6BoolAndTrue case6SourceBlock54KeysPart12Item2 (case6BoolAndTrue case6SourceBlock54KeysPart12Item3 rfl))))

theorem case6SourceBlock54RowsPart13Item0 : case6RowOk ((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart13Item0 : decide (((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry231 case6BEntryMem231 (by decide))

theorem case6SourceBlock54RowsPart13Item1 : case6RowOk ((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry232 case6BEntryMem232
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart13Item1 : decide (((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry232 case6BEntryMem232 (by decide))

theorem case6SourceBlock54RowsPart13Item2 : case6RowOk ((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry233 case6BEntryMem233
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart13Item2 : decide (((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry233 case6BEntryMem233 (by decide))

theorem case6SourceBlock54RowsPart13Item3 : case6RowOk ((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart13Item3 : decide (((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock54RowsPart13 : case6RowsForBlock54Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part13, List.all_cons, List.all_nil, case6SourceBlock54RowsPart13Item0, case6SourceBlock54RowsPart13Item1, case6SourceBlock54RowsPart13Item2, case6SourceBlock54RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart13 :
    case6RowsForBlock54Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart13Item0 (case6BoolAndTrue case6SourceBlock54KeysPart13Item1 (case6BoolAndTrue case6SourceBlock54KeysPart13Item2 (case6BoolAndTrue case6SourceBlock54KeysPart13Item3 rfl))))

theorem case6SourceBlock54RowsPart14Item0 : case6RowOk ((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart14Item0 : decide (((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202 (by decide))

theorem case6SourceBlock54RowsPart14Item1 : case6RowOk ((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry214 case6BEntryMem214
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart14Item1 : decide (((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry214 case6BEntryMem214 (by decide))

theorem case6SourceBlock54RowsPart14Item2 : case6RowOk ((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry234 case6BEntryMem234
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart14Item2 : decide (((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry234 case6BEntryMem234 (by decide))

theorem case6SourceBlock54RowsPart14Item3 : case6RowOk ((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry215 case6BEntryMem215
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart14Item3 : decide (((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry215 case6BEntryMem215 (by decide))

theorem case6SourceBlock54RowsPart14 : case6RowsForBlock54Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part14, List.all_cons, List.all_nil, case6SourceBlock54RowsPart14Item0, case6SourceBlock54RowsPart14Item1, case6SourceBlock54RowsPart14Item2, case6SourceBlock54RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock54KeysPart14 :
    case6RowsForBlock54Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((54,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart14Item0 (case6BoolAndTrue case6SourceBlock54KeysPart14Item1 (case6BoolAndTrue case6SourceBlock54KeysPart14Item2 (case6BoolAndTrue case6SourceBlock54KeysPart14Item3 rfl))))

theorem case6SourceBlock54RowsPart15Item0 : case6RowOk ((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry235 case6BEntryMem235
    (by decide) (by decide +kernel)
theorem case6SourceBlock54KeysPart15Item0 : decide (((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry235 case6BEntryMem235 (by decide))

theorem case6SourceBlock54RowsPart15 : case6RowsForBlock54Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock54Part15, List.all_cons, List.all_nil, case6SourceBlock54RowsPart15Item0, Bool.true_and]

theorem case6SourceBlock54KeysPart15 :
    case6RowsForBlock54Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨3,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock54KeysPart15Item0 rfl)

theorem case6SourceBlock54Rows :
    case6RangeCheck case6ActualBlockRowsOK 54 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock54.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock54 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock54RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock54RowsPart0 p hp

theorem case6SourceBlock54Keys :
    case6RangeCheck case6ActualBlockKeysOK 54 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock54.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock54 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock54KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock54KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
