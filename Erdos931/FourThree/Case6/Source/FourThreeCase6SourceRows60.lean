module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock60Enum :
    case6RangeCheck case6RowBlockCheck 60 1 = true := by decide +kernel

theorem case6SourceBlock60RowsPart0Item0 : case6RowOk ((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart0Item0 : decide (((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock60RowsPart0Item1 : case6RowOk ((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart0Item1 : decide (((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock60RowsPart0Item2 : case6RowOk ((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart0Item2 : decide (((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock60RowsPart0Item3 : case6RowOk ((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart0Item3 : decide (((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock60RowsPart0 : case6RowsForBlock60Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part0, List.all_cons, List.all_nil, case6SourceBlock60RowsPart0Item0, case6SourceBlock60RowsPart0Item1, case6SourceBlock60RowsPart0Item2, case6SourceBlock60RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart0 :
    case6RowsForBlock60Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart0Item0 (case6BoolAndTrue case6SourceBlock60KeysPart0Item1 (case6BoolAndTrue case6SourceBlock60KeysPart0Item2 (case6BoolAndTrue case6SourceBlock60KeysPart0Item3 rfl))))

theorem case6SourceBlock60RowsPart1Item0 : case6RowOk ((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart1Item0 : decide (((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock60RowsPart1Item1 : case6RowOk ((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart1Item1 : decide (((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock60RowsPart1Item2 : case6RowOk ((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart1Item2 : decide (((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock60RowsPart1Item3 : case6RowOk ((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart1Item3 : decide (((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock60RowsPart1 : case6RowsForBlock60Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part1, List.all_cons, List.all_nil, case6SourceBlock60RowsPart1Item0, case6SourceBlock60RowsPart1Item1, case6SourceBlock60RowsPart1Item2, case6SourceBlock60RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart1 :
    case6RowsForBlock60Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart1Item0 (case6BoolAndTrue case6SourceBlock60KeysPart1Item1 (case6BoolAndTrue case6SourceBlock60KeysPart1Item2 (case6BoolAndTrue case6SourceBlock60KeysPart1Item3 rfl))))

theorem case6SourceBlock60RowsPart2Item0 : case6RowOk ((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart2Item0 : decide (((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock60RowsPart2Item1 : case6RowOk ((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart2Item1 : decide (((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock60RowsPart2Item2 : case6RowOk ((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart2Item2 : decide (((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock60RowsPart2Item3 : case6RowOk ((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart2Item3 : decide (((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock60RowsPart2 : case6RowsForBlock60Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part2, List.all_cons, List.all_nil, case6SourceBlock60RowsPart2Item0, case6SourceBlock60RowsPart2Item1, case6SourceBlock60RowsPart2Item2, case6SourceBlock60RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart2 :
    case6RowsForBlock60Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart2Item0 (case6BoolAndTrue case6SourceBlock60KeysPart2Item1 (case6BoolAndTrue case6SourceBlock60KeysPart2Item2 (case6BoolAndTrue case6SourceBlock60KeysPart2Item3 rfl))))

theorem case6SourceBlock60RowsPart3Item0 : case6RowOk ((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart3Item0 : decide (((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock60RowsPart3Item1 : case6RowOk ((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart3Item1 : decide (((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock60RowsPart3Item2 : case6RowOk ((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart3Item2 : decide (((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock60RowsPart3Item3 : case6RowOk ((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart3Item3 : decide (((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock60RowsPart3 : case6RowsForBlock60Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part3, List.all_cons, List.all_nil, case6SourceBlock60RowsPart3Item0, case6SourceBlock60RowsPart3Item1, case6SourceBlock60RowsPart3Item2, case6SourceBlock60RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart3 :
    case6RowsForBlock60Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart3Item0 (case6BoolAndTrue case6SourceBlock60KeysPart3Item1 (case6BoolAndTrue case6SourceBlock60KeysPart3Item2 (case6BoolAndTrue case6SourceBlock60KeysPart3Item3 rfl))))

theorem case6SourceBlock60RowsPart4Item0 : case6RowOk ((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart4Item0 : decide (((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock60RowsPart4Item1 : case6RowOk ((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart4Item1 : decide (((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock60RowsPart4Item2 : case6RowOk ((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart4Item2 : decide (((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock60RowsPart4Item3 : case6RowOk ((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart4Item3 : decide (((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock60RowsPart4 : case6RowsForBlock60Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part4, List.all_cons, List.all_nil, case6SourceBlock60RowsPart4Item0, case6SourceBlock60RowsPart4Item1, case6SourceBlock60RowsPart4Item2, case6SourceBlock60RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart4 :
    case6RowsForBlock60Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart4Item0 (case6BoolAndTrue case6SourceBlock60KeysPart4Item1 (case6BoolAndTrue case6SourceBlock60KeysPart4Item2 (case6BoolAndTrue case6SourceBlock60KeysPart4Item3 rfl))))

theorem case6SourceBlock60RowsPart5Item0 : case6RowOk ((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart5Item0 : decide (((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock60RowsPart5Item1 : case6RowOk ((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart5Item1 : decide (((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock60RowsPart5Item2 : case6RowOk ((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart5Item2 : decide (((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock60RowsPart5Item3 : case6RowOk ((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart5Item3 : decide (((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151 (by decide))

theorem case6SourceBlock60RowsPart5 : case6RowsForBlock60Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part5, List.all_cons, List.all_nil, case6SourceBlock60RowsPart5Item0, case6SourceBlock60RowsPart5Item1, case6SourceBlock60RowsPart5Item2, case6SourceBlock60RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart5 :
    case6RowsForBlock60Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart5Item0 (case6BoolAndTrue case6SourceBlock60KeysPart5Item1 (case6BoolAndTrue case6SourceBlock60KeysPart5Item2 (case6BoolAndTrue case6SourceBlock60KeysPart5Item3 rfl))))

theorem case6SourceBlock60RowsPart6Item0 : case6RowOk ((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart6Item0 : decide (((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152 (by decide))

theorem case6SourceBlock60RowsPart6Item1 : case6RowOk ((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart6Item1 : decide (((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock60RowsPart6Item2 : case6RowOk ((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart6Item2 : decide (((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156 (by decide))

theorem case6SourceBlock60RowsPart6Item3 : case6RowOk ((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart6Item3 : decide (((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157 (by decide))

theorem case6SourceBlock60RowsPart6 : case6RowsForBlock60Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part6, List.all_cons, List.all_nil, case6SourceBlock60RowsPart6Item0, case6SourceBlock60RowsPart6Item1, case6SourceBlock60RowsPart6Item2, case6SourceBlock60RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart6 :
    case6RowsForBlock60Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart6Item0 (case6BoolAndTrue case6SourceBlock60KeysPart6Item1 (case6BoolAndTrue case6SourceBlock60KeysPart6Item2 (case6BoolAndTrue case6SourceBlock60KeysPart6Item3 rfl))))

theorem case6SourceBlock60RowsPart7Item0 : case6RowOk ((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart7Item0 : decide (((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160 (by decide))

theorem case6SourceBlock60RowsPart7Item1 : case6RowOk ((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart7Item1 : decide (((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164 (by decide))

theorem case6SourceBlock60RowsPart7Item2 : case6RowOk ((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart7Item2 : decide (((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165 (by decide))

theorem case6SourceBlock60RowsPart7Item3 : case6RowOk ((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart7Item3 : decide (((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock60RowsPart7 : case6RowsForBlock60Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part7, List.all_cons, List.all_nil, case6SourceBlock60RowsPart7Item0, case6SourceBlock60RowsPart7Item1, case6SourceBlock60RowsPart7Item2, case6SourceBlock60RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart7 :
    case6RowsForBlock60Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart7Item0 (case6BoolAndTrue case6SourceBlock60KeysPart7Item1 (case6BoolAndTrue case6SourceBlock60KeysPart7Item2 (case6BoolAndTrue case6SourceBlock60KeysPart7Item3 rfl))))

theorem case6SourceBlock60RowsPart8Item0 : case6RowOk ((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart8Item0 : decide (((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock60RowsPart8Item1 : case6RowOk ((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart8Item1 : decide (((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock60RowsPart8Item2 : case6RowOk ((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart8Item2 : decide (((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock60RowsPart8Item3 : case6RowOk ((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart8Item3 : decide (((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock60RowsPart8 : case6RowsForBlock60Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part8, List.all_cons, List.all_nil, case6SourceBlock60RowsPart8Item0, case6SourceBlock60RowsPart8Item1, case6SourceBlock60RowsPart8Item2, case6SourceBlock60RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart8 :
    case6RowsForBlock60Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart8Item0 (case6BoolAndTrue case6SourceBlock60KeysPart8Item1 (case6BoolAndTrue case6SourceBlock60KeysPart8Item2 (case6BoolAndTrue case6SourceBlock60KeysPart8Item3 rfl))))

theorem case6SourceBlock60RowsPart9Item0 : case6RowOk ((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock60KeysPart9Item0 : decide (((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock60RowsPart9 : case6RowsForBlock60Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part9, List.all_cons, List.all_nil, case6SourceBlock60RowsPart9Item0, Bool.true_and]

theorem case6SourceBlock60KeysPart9 :
    case6RowsForBlock60Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart9Item0 rfl)

theorem case6SourceBlock60Rows :
    case6RangeCheck case6ActualBlockRowsOK 60 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock60.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock60 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock60RowsPart0 p hp

theorem case6SourceBlock60Keys :
    case6RangeCheck case6ActualBlockKeysOK 60 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock60.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock60 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock60KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
