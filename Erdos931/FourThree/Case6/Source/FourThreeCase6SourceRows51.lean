module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock51Enum :
    case6RangeCheck case6RowBlockCheck 51 1 = true := by decide +kernel

theorem case6SourceBlock51RowsPart0Item0 : case6RowOk ((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart0Item0 : decide (((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock51RowsPart0Item1 : case6RowOk ((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart0Item1 : decide (((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock51RowsPart0Item2 : case6RowOk ((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart0Item2 : decide (((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock51RowsPart0Item3 : case6RowOk ((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart0Item3 : decide (((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock51RowsPart0 : case6RowsForBlock51Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part0, List.all_cons, List.all_nil, case6SourceBlock51RowsPart0Item0, case6SourceBlock51RowsPart0Item1, case6SourceBlock51RowsPart0Item2, case6SourceBlock51RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart0 :
    case6RowsForBlock51Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart0Item0 (case6BoolAndTrue case6SourceBlock51KeysPart0Item1 (case6BoolAndTrue case6SourceBlock51KeysPart0Item2 (case6BoolAndTrue case6SourceBlock51KeysPart0Item3 rfl))))

theorem case6SourceBlock51RowsPart1Item0 : case6RowOk ((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart1Item0 : decide (((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock51RowsPart1Item1 : case6RowOk ((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart1Item1 : decide (((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock51RowsPart1Item2 : case6RowOk ((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart1Item2 : decide (((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock51RowsPart1Item3 : case6RowOk ((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart1Item3 : decide (((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock51RowsPart1 : case6RowsForBlock51Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part1, List.all_cons, List.all_nil, case6SourceBlock51RowsPart1Item0, case6SourceBlock51RowsPart1Item1, case6SourceBlock51RowsPart1Item2, case6SourceBlock51RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart1 :
    case6RowsForBlock51Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart1Item0 (case6BoolAndTrue case6SourceBlock51KeysPart1Item1 (case6BoolAndTrue case6SourceBlock51KeysPart1Item2 (case6BoolAndTrue case6SourceBlock51KeysPart1Item3 rfl))))

theorem case6SourceBlock51RowsPart2Item0 : case6RowOk ((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart2Item0 : decide (((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock51RowsPart2Item1 : case6RowOk ((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart2Item1 : decide (((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock51RowsPart2Item2 : case6RowOk ((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart2Item2 : decide (((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock51RowsPart2Item3 : case6RowOk ((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart2Item3 : decide (((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock51RowsPart2 : case6RowsForBlock51Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part2, List.all_cons, List.all_nil, case6SourceBlock51RowsPart2Item0, case6SourceBlock51RowsPart2Item1, case6SourceBlock51RowsPart2Item2, case6SourceBlock51RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart2 :
    case6RowsForBlock51Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart2Item0 (case6BoolAndTrue case6SourceBlock51KeysPart2Item1 (case6BoolAndTrue case6SourceBlock51KeysPart2Item2 (case6BoolAndTrue case6SourceBlock51KeysPart2Item3 rfl))))

theorem case6SourceBlock51RowsPart3Item0 : case6RowOk ((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart3Item0 : decide (((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock51RowsPart3Item1 : case6RowOk ((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart3Item1 : decide (((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock51RowsPart3Item2 : case6RowOk ((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart3Item2 : decide (((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock51RowsPart3Item3 : case6RowOk ((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart3Item3 : decide (((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock51RowsPart3 : case6RowsForBlock51Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part3, List.all_cons, List.all_nil, case6SourceBlock51RowsPart3Item0, case6SourceBlock51RowsPart3Item1, case6SourceBlock51RowsPart3Item2, case6SourceBlock51RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart3 :
    case6RowsForBlock51Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart3Item0 (case6BoolAndTrue case6SourceBlock51KeysPart3Item1 (case6BoolAndTrue case6SourceBlock51KeysPart3Item2 (case6BoolAndTrue case6SourceBlock51KeysPart3Item3 rfl))))

theorem case6SourceBlock51RowsPart4Item0 : case6RowOk ((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart4Item0 : decide (((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock51RowsPart4Item1 : case6RowOk ((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart4Item1 : decide (((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock51RowsPart4Item2 : case6RowOk ((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart4Item2 : decide (((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock51RowsPart4Item3 : case6RowOk ((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart4Item3 : decide (((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock51RowsPart4 : case6RowsForBlock51Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part4, List.all_cons, List.all_nil, case6SourceBlock51RowsPart4Item0, case6SourceBlock51RowsPart4Item1, case6SourceBlock51RowsPart4Item2, case6SourceBlock51RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart4 :
    case6RowsForBlock51Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart4Item0 (case6BoolAndTrue case6SourceBlock51KeysPart4Item1 (case6BoolAndTrue case6SourceBlock51KeysPart4Item2 (case6BoolAndTrue case6SourceBlock51KeysPart4Item3 rfl))))

theorem case6SourceBlock51RowsPart5Item0 : case6RowOk ((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart5Item0 : decide (((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock51RowsPart5Item1 : case6RowOk ((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart5Item1 : decide (((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock51RowsPart5Item2 : case6RowOk ((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart5Item2 : decide (((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock51RowsPart5Item3 : case6RowOk ((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart5Item3 : decide (((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock51RowsPart5 : case6RowsForBlock51Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part5, List.all_cons, List.all_nil, case6SourceBlock51RowsPart5Item0, case6SourceBlock51RowsPart5Item1, case6SourceBlock51RowsPart5Item2, case6SourceBlock51RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart5 :
    case6RowsForBlock51Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart5Item0 (case6BoolAndTrue case6SourceBlock51KeysPart5Item1 (case6BoolAndTrue case6SourceBlock51KeysPart5Item2 (case6BoolAndTrue case6SourceBlock51KeysPart5Item3 rfl))))

theorem case6SourceBlock51RowsPart6Item0 : case6RowOk ((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart6Item0 : decide (((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171 (by decide))

theorem case6SourceBlock51RowsPart6Item1 : case6RowOk ((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart6Item1 : decide (((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172 (by decide))

theorem case6SourceBlock51RowsPart6Item2 : case6RowOk ((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart6Item2 : decide (((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock51RowsPart6Item3 : case6RowOk ((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart6Item3 : decide (((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock51RowsPart6 : case6RowsForBlock51Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part6, List.all_cons, List.all_nil, case6SourceBlock51RowsPart6Item0, case6SourceBlock51RowsPart6Item1, case6SourceBlock51RowsPart6Item2, case6SourceBlock51RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart6 :
    case6RowsForBlock51Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart6Item0 (case6BoolAndTrue case6SourceBlock51KeysPart6Item1 (case6BoolAndTrue case6SourceBlock51KeysPart6Item2 (case6BoolAndTrue case6SourceBlock51KeysPart6Item3 rfl))))

theorem case6SourceBlock51RowsPart7Item0 : case6RowOk ((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart7Item0 : decide (((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock51RowsPart7Item1 : case6RowOk ((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart7Item1 : decide (((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock51RowsPart7Item2 : case6RowOk ((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart7Item2 : decide (((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock51RowsPart7Item3 : case6RowOk ((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart7Item3 : decide (((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock51RowsPart7 : case6RowsForBlock51Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part7, List.all_cons, List.all_nil, case6SourceBlock51RowsPart7Item0, case6SourceBlock51RowsPart7Item1, case6SourceBlock51RowsPart7Item2, case6SourceBlock51RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart7 :
    case6RowsForBlock51Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart7Item0 (case6BoolAndTrue case6SourceBlock51KeysPart7Item1 (case6BoolAndTrue case6SourceBlock51KeysPart7Item2 (case6BoolAndTrue case6SourceBlock51KeysPart7Item3 rfl))))

theorem case6SourceBlock51RowsPart8Item0 : case6RowOk ((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart8Item0 : decide (((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock51RowsPart8Item1 : case6RowOk ((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart8Item1 : decide (((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock51RowsPart8Item2 : case6RowOk ((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart8Item2 : decide (((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock51RowsPart8Item3 : case6RowOk ((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart8Item3 : decide (((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock51RowsPart8 : case6RowsForBlock51Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part8, List.all_cons, List.all_nil, case6SourceBlock51RowsPart8Item0, case6SourceBlock51RowsPart8Item1, case6SourceBlock51RowsPart8Item2, case6SourceBlock51RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart8 :
    case6RowsForBlock51Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart8Item0 (case6BoolAndTrue case6SourceBlock51KeysPart8Item1 (case6BoolAndTrue case6SourceBlock51KeysPart8Item2 (case6BoolAndTrue case6SourceBlock51KeysPart8Item3 rfl))))

theorem case6SourceBlock51RowsPart9Item0 : case6RowOk ((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart9Item0 : decide (((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock51RowsPart9Item1 : case6RowOk ((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart9Item1 : decide (((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock51RowsPart9Item2 : case6RowOk ((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart9Item2 : decide (((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock51RowsPart9Item3 : case6RowOk ((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart9Item3 : decide (((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock51RowsPart9 : case6RowsForBlock51Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part9, List.all_cons, List.all_nil, case6SourceBlock51RowsPart9Item0, case6SourceBlock51RowsPart9Item1, case6SourceBlock51RowsPart9Item2, case6SourceBlock51RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart9 :
    case6RowsForBlock51Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart9Item0 (case6BoolAndTrue case6SourceBlock51KeysPart9Item1 (case6BoolAndTrue case6SourceBlock51KeysPart9Item2 (case6BoolAndTrue case6SourceBlock51KeysPart9Item3 rfl))))

theorem case6SourceBlock51RowsPart10Item0 : case6RowOk ((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart10Item0 : decide (((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock51RowsPart10Item1 : case6RowOk ((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart10Item1 : decide (((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock51RowsPart10Item2 : case6RowOk ((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart10Item2 : decide (((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock51RowsPart10Item3 : case6RowOk ((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (by decide +kernel)
theorem case6SourceBlock51KeysPart10Item3 : decide (((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock51RowsPart10 : case6RowsForBlock51Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part10, List.all_cons, List.all_nil, case6SourceBlock51RowsPart10Item0, case6SourceBlock51RowsPart10Item1, case6SourceBlock51RowsPart10Item2, case6SourceBlock51RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart10 :
    case6RowsForBlock51Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart10Item0 (case6BoolAndTrue case6SourceBlock51KeysPart10Item1 (case6BoolAndTrue case6SourceBlock51KeysPart10Item2 (case6BoolAndTrue case6SourceBlock51KeysPart10Item3 rfl))))

theorem case6SourceBlock51Rows :
    case6RangeCheck case6ActualBlockRowsOK 51 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock51.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock51 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock51RowsPart0 p hp

theorem case6SourceBlock51Keys :
    case6RangeCheck case6ActualBlockKeysOK 51 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock51.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock51 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock51KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
