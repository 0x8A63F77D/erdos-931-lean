module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock56Enum :
    case6RangeCheck case6RowBlockCheck 56 1 = true := by decide +kernel

theorem case6SourceBlock56RowsPart0Item0 : case6RowOk ((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart0Item0 : decide (((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock56RowsPart0Item1 : case6RowOk ((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart0Item1 : decide (((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock56RowsPart0Item2 : case6RowOk ((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart0Item2 : decide (((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock56RowsPart0Item3 : case6RowOk ((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart0Item3 : decide (((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock56RowsPart0 : case6RowsForBlock56Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part0, List.all_cons, List.all_nil, case6SourceBlock56RowsPart0Item0, case6SourceBlock56RowsPart0Item1, case6SourceBlock56RowsPart0Item2, case6SourceBlock56RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart0 :
    case6RowsForBlock56Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart0Item0 (case6BoolAndTrue case6SourceBlock56KeysPart0Item1 (case6BoolAndTrue case6SourceBlock56KeysPart0Item2 (case6BoolAndTrue case6SourceBlock56KeysPart0Item3 rfl))))

theorem case6SourceBlock56RowsPart1Item0 : case6RowOk ((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart1Item0 : decide (((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock56RowsPart1Item1 : case6RowOk ((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart1Item1 : decide (((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock56RowsPart1Item2 : case6RowOk ((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart1Item2 : decide (((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock56RowsPart1Item3 : case6RowOk ((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart1Item3 : decide (((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock56RowsPart1 : case6RowsForBlock56Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part1, List.all_cons, List.all_nil, case6SourceBlock56RowsPart1Item0, case6SourceBlock56RowsPart1Item1, case6SourceBlock56RowsPart1Item2, case6SourceBlock56RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart1 :
    case6RowsForBlock56Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart1Item0 (case6BoolAndTrue case6SourceBlock56KeysPart1Item1 (case6BoolAndTrue case6SourceBlock56KeysPart1Item2 (case6BoolAndTrue case6SourceBlock56KeysPart1Item3 rfl))))

theorem case6SourceBlock56RowsPart2Item0 : case6RowOk ((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart2Item0 : decide (((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock56RowsPart2Item1 : case6RowOk ((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart2Item1 : decide (((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock56RowsPart2Item2 : case6RowOk ((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart2Item2 : decide (((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock56RowsPart2Item3 : case6RowOk ((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart2Item3 : decide (((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock56RowsPart2 : case6RowsForBlock56Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part2, List.all_cons, List.all_nil, case6SourceBlock56RowsPart2Item0, case6SourceBlock56RowsPart2Item1, case6SourceBlock56RowsPart2Item2, case6SourceBlock56RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart2 :
    case6RowsForBlock56Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart2Item0 (case6BoolAndTrue case6SourceBlock56KeysPart2Item1 (case6BoolAndTrue case6SourceBlock56KeysPart2Item2 (case6BoolAndTrue case6SourceBlock56KeysPart2Item3 rfl))))

theorem case6SourceBlock56RowsPart3Item0 : case6RowOk ((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart3Item0 : decide (((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock56RowsPart3Item1 : case6RowOk ((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart3Item1 : decide (((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock56RowsPart3Item2 : case6RowOk ((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart3Item2 : decide (((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock56RowsPart3Item3 : case6RowOk ((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart3Item3 : decide (((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock56RowsPart3 : case6RowsForBlock56Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part3, List.all_cons, List.all_nil, case6SourceBlock56RowsPart3Item0, case6SourceBlock56RowsPart3Item1, case6SourceBlock56RowsPart3Item2, case6SourceBlock56RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart3 :
    case6RowsForBlock56Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart3Item0 (case6BoolAndTrue case6SourceBlock56KeysPart3Item1 (case6BoolAndTrue case6SourceBlock56KeysPart3Item2 (case6BoolAndTrue case6SourceBlock56KeysPart3Item3 rfl))))

theorem case6SourceBlock56RowsPart4Item0 : case6RowOk ((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart4Item0 : decide (((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock56RowsPart4Item1 : case6RowOk ((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart4Item1 : decide (((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock56RowsPart4Item2 : case6RowOk ((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart4Item2 : decide (((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock56RowsPart4Item3 : case6RowOk ((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart4Item3 : decide (((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock56RowsPart4 : case6RowsForBlock56Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part4, List.all_cons, List.all_nil, case6SourceBlock56RowsPart4Item0, case6SourceBlock56RowsPart4Item1, case6SourceBlock56RowsPart4Item2, case6SourceBlock56RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart4 :
    case6RowsForBlock56Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart4Item0 (case6BoolAndTrue case6SourceBlock56KeysPart4Item1 (case6BoolAndTrue case6SourceBlock56KeysPart4Item2 (case6BoolAndTrue case6SourceBlock56KeysPart4Item3 rfl))))

theorem case6SourceBlock56RowsPart5Item0 : case6RowOk ((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart5Item0 : decide (((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock56RowsPart5Item1 : case6RowOk ((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart5Item1 : decide (((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock56RowsPart5Item2 : case6RowOk ((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart5Item2 : decide (((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock56RowsPart5Item3 : case6RowOk ((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart5Item3 : decide (((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock56RowsPart5 : case6RowsForBlock56Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part5, List.all_cons, List.all_nil, case6SourceBlock56RowsPart5Item0, case6SourceBlock56RowsPart5Item1, case6SourceBlock56RowsPart5Item2, case6SourceBlock56RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart5 :
    case6RowsForBlock56Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart5Item0 (case6BoolAndTrue case6SourceBlock56KeysPart5Item1 (case6BoolAndTrue case6SourceBlock56KeysPart5Item2 (case6BoolAndTrue case6SourceBlock56KeysPart5Item3 rfl))))

theorem case6SourceBlock56RowsPart6Item0 : case6RowOk ((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart6Item0 : decide (((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock56RowsPart6Item1 : case6RowOk ((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart6Item1 : decide (((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock56RowsPart6Item2 : case6RowOk ((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart6Item2 : decide (((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock56RowsPart6Item3 : case6RowOk ((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart6Item3 : decide (((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock56RowsPart6 : case6RowsForBlock56Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part6, List.all_cons, List.all_nil, case6SourceBlock56RowsPart6Item0, case6SourceBlock56RowsPart6Item1, case6SourceBlock56RowsPart6Item2, case6SourceBlock56RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock56KeysPart6 :
    case6RowsForBlock56Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart6Item0 (case6BoolAndTrue case6SourceBlock56KeysPart6Item1 (case6BoolAndTrue case6SourceBlock56KeysPart6Item2 (case6BoolAndTrue case6SourceBlock56KeysPart6Item3 rfl))))

theorem case6SourceBlock56RowsPart7Item0 : case6RowOk ((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart7Item0 : decide (((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock56RowsPart7Item1 : case6RowOk ((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (by decide +kernel)
theorem case6SourceBlock56KeysPart7Item1 : decide (((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock56RowsPart7 : case6RowsForBlock56Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock56Part7, List.all_cons, List.all_nil, case6SourceBlock56RowsPart7Item0, case6SourceBlock56RowsPart7Item1, Bool.true_and]

theorem case6SourceBlock56KeysPart7 :
    case6RowsForBlock56Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((56,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock56KeysPart7Item0 (case6BoolAndTrue case6SourceBlock56KeysPart7Item1 rfl))

theorem case6SourceBlock56Rows :
    case6RangeCheck case6ActualBlockRowsOK 56 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock56.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock56 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock56RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock56RowsPart0 p hp

theorem case6SourceBlock56Keys :
    case6RangeCheck case6ActualBlockKeysOK 56 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock56.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock56 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock56KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock56KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
