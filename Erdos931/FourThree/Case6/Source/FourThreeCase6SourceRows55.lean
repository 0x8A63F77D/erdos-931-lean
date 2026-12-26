module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock55Enum :
    case6RangeCheck case6RowBlockCheck 55 1 = true := by decide +kernel

theorem case6SourceBlock55RowsPart0Item0 : case6RowOk ((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart0Item0 : decide (((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock55RowsPart0Item1 : case6RowOk ((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart0Item1 : decide (((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock55RowsPart0Item2 : case6RowOk ((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart0Item2 : decide (((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock55RowsPart0Item3 : case6RowOk ((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart0Item3 : decide (((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock55RowsPart0 : case6RowsForBlock55Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part0, List.all_cons, List.all_nil, case6SourceBlock55RowsPart0Item0, case6SourceBlock55RowsPart0Item1, case6SourceBlock55RowsPart0Item2, case6SourceBlock55RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart0 :
    case6RowsForBlock55Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart0Item0 (case6BoolAndTrue case6SourceBlock55KeysPart0Item1 (case6BoolAndTrue case6SourceBlock55KeysPart0Item2 (case6BoolAndTrue case6SourceBlock55KeysPart0Item3 rfl))))

theorem case6SourceBlock55RowsPart1Item0 : case6RowOk ((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart1Item0 : decide (((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock55RowsPart1Item1 : case6RowOk ((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart1Item1 : decide (((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock55RowsPart1Item2 : case6RowOk ((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart1Item2 : decide (((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock55RowsPart1Item3 : case6RowOk ((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart1Item3 : decide (((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock55RowsPart1 : case6RowsForBlock55Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part1, List.all_cons, List.all_nil, case6SourceBlock55RowsPart1Item0, case6SourceBlock55RowsPart1Item1, case6SourceBlock55RowsPart1Item2, case6SourceBlock55RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart1 :
    case6RowsForBlock55Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart1Item0 (case6BoolAndTrue case6SourceBlock55KeysPart1Item1 (case6BoolAndTrue case6SourceBlock55KeysPart1Item2 (case6BoolAndTrue case6SourceBlock55KeysPart1Item3 rfl))))

theorem case6SourceBlock55RowsPart2Item0 : case6RowOk ((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart2Item0 : decide (((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126 (by decide))

theorem case6SourceBlock55RowsPart2Item1 : case6RowOk ((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart2Item1 : decide (((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock55RowsPart2Item2 : case6RowOk ((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart2Item2 : decide (((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock55RowsPart2Item3 : case6RowOk ((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart2Item3 : decide (((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock55RowsPart2 : case6RowsForBlock55Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part2, List.all_cons, List.all_nil, case6SourceBlock55RowsPart2Item0, case6SourceBlock55RowsPart2Item1, case6SourceBlock55RowsPart2Item2, case6SourceBlock55RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart2 :
    case6RowsForBlock55Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart2Item0 (case6BoolAndTrue case6SourceBlock55KeysPart2Item1 (case6BoolAndTrue case6SourceBlock55KeysPart2Item2 (case6BoolAndTrue case6SourceBlock55KeysPart2Item3 rfl))))

theorem case6SourceBlock55RowsPart3Item0 : case6RowOk ((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart3Item0 : decide (((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock55RowsPart3Item1 : case6RowOk ((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart3Item1 : decide (((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock55RowsPart3Item2 : case6RowOk ((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart3Item2 : decide (((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock55RowsPart3Item3 : case6RowOk ((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart3Item3 : decide (((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134 (by decide))

theorem case6SourceBlock55RowsPart3 : case6RowsForBlock55Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part3, List.all_cons, List.all_nil, case6SourceBlock55RowsPart3Item0, case6SourceBlock55RowsPart3Item1, case6SourceBlock55RowsPart3Item2, case6SourceBlock55RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart3 :
    case6RowsForBlock55Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart3Item0 (case6BoolAndTrue case6SourceBlock55KeysPart3Item1 (case6BoolAndTrue case6SourceBlock55KeysPart3Item2 (case6BoolAndTrue case6SourceBlock55KeysPart3Item3 rfl))))

theorem case6SourceBlock55RowsPart4Item0 : case6RowOk ((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart4Item0 : decide (((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock55RowsPart4Item1 : case6RowOk ((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart4Item1 : decide (((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock55RowsPart4Item2 : case6RowOk ((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart4Item2 : decide (((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock55RowsPart4Item3 : case6RowOk ((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart4Item3 : decide (((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock55RowsPart4 : case6RowsForBlock55Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part4, List.all_cons, List.all_nil, case6SourceBlock55RowsPart4Item0, case6SourceBlock55RowsPart4Item1, case6SourceBlock55RowsPart4Item2, case6SourceBlock55RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart4 :
    case6RowsForBlock55Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart4Item0 (case6BoolAndTrue case6SourceBlock55KeysPart4Item1 (case6BoolAndTrue case6SourceBlock55KeysPart4Item2 (case6BoolAndTrue case6SourceBlock55KeysPart4Item3 rfl))))

theorem case6SourceBlock55RowsPart5Item0 : case6RowOk ((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart5Item0 : decide (((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140 (by decide))

theorem case6SourceBlock55RowsPart5Item1 : case6RowOk ((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart5Item1 : decide (((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock55RowsPart5Item2 : case6RowOk ((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart5Item2 : decide (((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock55RowsPart5Item3 : case6RowOk ((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart5Item3 : decide (((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144 (by decide))

theorem case6SourceBlock55RowsPart5 : case6RowsForBlock55Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part5, List.all_cons, List.all_nil, case6SourceBlock55RowsPart5Item0, case6SourceBlock55RowsPart5Item1, case6SourceBlock55RowsPart5Item2, case6SourceBlock55RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart5 :
    case6RowsForBlock55Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart5Item0 (case6BoolAndTrue case6SourceBlock55KeysPart5Item1 (case6BoolAndTrue case6SourceBlock55KeysPart5Item2 (case6BoolAndTrue case6SourceBlock55KeysPart5Item3 rfl))))

theorem case6SourceBlock55RowsPart6Item0 : case6RowOk ((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart6Item0 : decide (((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146 (by decide))

theorem case6SourceBlock55RowsPart6Item1 : case6RowOk ((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart6Item1 : decide (((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock55RowsPart6Item2 : case6RowOk ((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart6Item2 : decide (((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock55RowsPart6Item3 : case6RowOk ((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart6Item3 : decide (((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock55RowsPart6 : case6RowsForBlock55Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part6, List.all_cons, List.all_nil, case6SourceBlock55RowsPart6Item0, case6SourceBlock55RowsPart6Item1, case6SourceBlock55RowsPart6Item2, case6SourceBlock55RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart6 :
    case6RowsForBlock55Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart6Item0 (case6BoolAndTrue case6SourceBlock55KeysPart6Item1 (case6BoolAndTrue case6SourceBlock55KeysPart6Item2 (case6BoolAndTrue case6SourceBlock55KeysPart6Item3 rfl))))

theorem case6SourceBlock55RowsPart7Item0 : case6RowOk ((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart7Item0 : decide (((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151 (by decide))

theorem case6SourceBlock55RowsPart7Item1 : case6RowOk ((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart7Item1 : decide (((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152 (by decide))

theorem case6SourceBlock55RowsPart7Item2 : case6RowOk ((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart7Item2 : decide (((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153 (by decide))

theorem case6SourceBlock55RowsPart7Item3 : case6RowOk ((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart7Item3 : decide (((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock55RowsPart7 : case6RowsForBlock55Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part7, List.all_cons, List.all_nil, case6SourceBlock55RowsPart7Item0, case6SourceBlock55RowsPart7Item1, case6SourceBlock55RowsPart7Item2, case6SourceBlock55RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart7 :
    case6RowsForBlock55Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart7Item0 (case6BoolAndTrue case6SourceBlock55KeysPart7Item1 (case6BoolAndTrue case6SourceBlock55KeysPart7Item2 (case6BoolAndTrue case6SourceBlock55KeysPart7Item3 rfl))))

theorem case6SourceBlock55RowsPart8Item0 : case6RowOk ((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart8Item0 : decide (((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156 (by decide))

theorem case6SourceBlock55RowsPart8Item1 : case6RowOk ((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart8Item1 : decide (((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157 (by decide))

theorem case6SourceBlock55RowsPart8Item2 : case6RowOk ((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart8Item2 : decide (((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158 (by decide))

theorem case6SourceBlock55RowsPart8Item3 : case6RowOk ((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart8Item3 : decide (((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160 (by decide))

theorem case6SourceBlock55RowsPart8 : case6RowsForBlock55Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part8, List.all_cons, List.all_nil, case6SourceBlock55RowsPart8Item0, case6SourceBlock55RowsPart8Item1, case6SourceBlock55RowsPart8Item2, case6SourceBlock55RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart8 :
    case6RowsForBlock55Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart8Item0 (case6BoolAndTrue case6SourceBlock55KeysPart8Item1 (case6BoolAndTrue case6SourceBlock55KeysPart8Item2 (case6BoolAndTrue case6SourceBlock55KeysPart8Item3 rfl))))

theorem case6SourceBlock55RowsPart9Item0 : case6RowOk ((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart9Item0 : decide (((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161 (by decide))

theorem case6SourceBlock55RowsPart9Item1 : case6RowOk ((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart9Item1 : decide (((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164 (by decide))

theorem case6SourceBlock55RowsPart9Item2 : case6RowOk ((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart9Item2 : decide (((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165 (by decide))

theorem case6SourceBlock55RowsPart9Item3 : case6RowOk ((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart9Item3 : decide (((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166 (by decide))

theorem case6SourceBlock55RowsPart9 : case6RowsForBlock55Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part9, List.all_cons, List.all_nil, case6SourceBlock55RowsPart9Item0, case6SourceBlock55RowsPart9Item1, case6SourceBlock55RowsPart9Item2, case6SourceBlock55RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart9 :
    case6RowsForBlock55Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart9Item0 (case6BoolAndTrue case6SourceBlock55KeysPart9Item1 (case6BoolAndTrue case6SourceBlock55KeysPart9Item2 (case6BoolAndTrue case6SourceBlock55KeysPart9Item3 rfl))))

theorem case6SourceBlock55RowsPart10Item0 : case6RowOk ((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart10Item0 : decide (((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168 (by decide))

theorem case6SourceBlock55RowsPart10Item1 : case6RowOk ((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart10Item1 : decide (((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171 (by decide))

theorem case6SourceBlock55RowsPart10Item2 : case6RowOk ((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart10Item2 : decide (((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172 (by decide))

theorem case6SourceBlock55RowsPart10Item3 : case6RowOk ((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart10Item3 : decide (((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock55RowsPart10 : case6RowsForBlock55Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part10, List.all_cons, List.all_nil, case6SourceBlock55RowsPart10Item0, case6SourceBlock55RowsPart10Item1, case6SourceBlock55RowsPart10Item2, case6SourceBlock55RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart10 :
    case6RowsForBlock55Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart10Item0 (case6BoolAndTrue case6SourceBlock55KeysPart10Item1 (case6BoolAndTrue case6SourceBlock55KeysPart10Item2 (case6BoolAndTrue case6SourceBlock55KeysPart10Item3 rfl))))

theorem case6SourceBlock55RowsPart11Item0 : case6RowOk ((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart11Item0 : decide (((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock55RowsPart11Item1 : case6RowOk ((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart11Item1 : decide (((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock55RowsPart11Item2 : case6RowOk ((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart11Item2 : decide (((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock55RowsPart11Item3 : case6RowOk ((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart11Item3 : decide (((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock55RowsPart11 : case6RowsForBlock55Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part11, List.all_cons, List.all_nil, case6SourceBlock55RowsPart11Item0, case6SourceBlock55RowsPart11Item1, case6SourceBlock55RowsPart11Item2, case6SourceBlock55RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart11 :
    case6RowsForBlock55Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart11Item0 (case6BoolAndTrue case6SourceBlock55KeysPart11Item1 (case6BoolAndTrue case6SourceBlock55KeysPart11Item2 (case6BoolAndTrue case6SourceBlock55KeysPart11Item3 rfl))))

theorem case6SourceBlock55RowsPart12Item0 : case6RowOk ((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart12Item0 : decide (((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock55RowsPart12Item1 : case6RowOk ((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart12Item1 : decide (((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock55RowsPart12Item2 : case6RowOk ((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart12Item2 : decide (((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock55RowsPart12Item3 : case6RowOk ((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock55KeysPart12Item3 : decide (((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock55RowsPart12 : case6RowsForBlock55Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock55Part12, List.all_cons, List.all_nil, case6SourceBlock55RowsPart12Item0, case6SourceBlock55RowsPart12Item1, case6SourceBlock55RowsPart12Item2, case6SourceBlock55RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock55KeysPart12 :
    case6RowsForBlock55Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((55,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock55KeysPart12Item0 (case6BoolAndTrue case6SourceBlock55KeysPart12Item1 (case6BoolAndTrue case6SourceBlock55KeysPart12Item2 (case6BoolAndTrue case6SourceBlock55KeysPart12Item3 rfl))))

theorem case6SourceBlock55Rows :
    case6RangeCheck case6ActualBlockRowsOK 55 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock55.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock55 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock55RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock55RowsPart0 p hp

theorem case6SourceBlock55Keys :
    case6RangeCheck case6ActualBlockKeysOK 55 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock55.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock55 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock55KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock55KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
