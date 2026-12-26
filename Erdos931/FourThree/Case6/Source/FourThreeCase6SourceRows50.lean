module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock50Enum :
    case6RangeCheck case6RowBlockCheck 50 1 = true := by decide +kernel

theorem case6SourceBlock50RowsPart0Item0 : case6RowOk ((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart0Item0 : decide (((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock50RowsPart0Item1 : case6RowOk ((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart0Item1 : decide (((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock50RowsPart0Item2 : case6RowOk ((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart0Item2 : decide (((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock50RowsPart0Item3 : case6RowOk ((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart0Item3 : decide (((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock50RowsPart0 : case6RowsForBlock50Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part0, List.all_cons, List.all_nil, case6SourceBlock50RowsPart0Item0, case6SourceBlock50RowsPart0Item1, case6SourceBlock50RowsPart0Item2, case6SourceBlock50RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart0 :
    case6RowsForBlock50Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart0Item0 (case6BoolAndTrue case6SourceBlock50KeysPart0Item1 (case6BoolAndTrue case6SourceBlock50KeysPart0Item2 (case6BoolAndTrue case6SourceBlock50KeysPart0Item3 rfl))))

theorem case6SourceBlock50RowsPart1Item0 : case6RowOk ((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart1Item0 : decide (((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock50RowsPart1Item1 : case6RowOk ((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart1Item1 : decide (((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock50RowsPart1Item2 : case6RowOk ((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart1Item2 : decide (((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock50RowsPart1Item3 : case6RowOk ((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart1Item3 : decide (((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock50RowsPart1 : case6RowsForBlock50Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part1, List.all_cons, List.all_nil, case6SourceBlock50RowsPart1Item0, case6SourceBlock50RowsPart1Item1, case6SourceBlock50RowsPart1Item2, case6SourceBlock50RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart1 :
    case6RowsForBlock50Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart1Item0 (case6BoolAndTrue case6SourceBlock50KeysPart1Item1 (case6BoolAndTrue case6SourceBlock50KeysPart1Item2 (case6BoolAndTrue case6SourceBlock50KeysPart1Item3 rfl))))

theorem case6SourceBlock50RowsPart2Item0 : case6RowOk ((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart2Item0 : decide (((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126 (by decide))

theorem case6SourceBlock50RowsPart2Item1 : case6RowOk ((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry127 case6BEntryMem127
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart2Item1 : decide (((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry127 case6BEntryMem127 (by decide))

theorem case6SourceBlock50RowsPart2Item2 : case6RowOk ((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart2Item2 : decide (((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock50RowsPart2Item3 : case6RowOk ((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart2Item3 : decide (((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock50RowsPart2 : case6RowsForBlock50Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part2, List.all_cons, List.all_nil, case6SourceBlock50RowsPart2Item0, case6SourceBlock50RowsPart2Item1, case6SourceBlock50RowsPart2Item2, case6SourceBlock50RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart2 :
    case6RowsForBlock50Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart2Item0 (case6BoolAndTrue case6SourceBlock50KeysPart2Item1 (case6BoolAndTrue case6SourceBlock50KeysPart2Item2 (case6BoolAndTrue case6SourceBlock50KeysPart2Item3 rfl))))

theorem case6SourceBlock50RowsPart3Item0 : case6RowOk ((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart3Item0 : decide (((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock50RowsPart3Item1 : case6RowOk ((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart3Item1 : decide (((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock50RowsPart3Item2 : case6RowOk ((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart3Item2 : decide (((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock50RowsPart3Item3 : case6RowOk ((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart3Item3 : decide (((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock50RowsPart3 : case6RowsForBlock50Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part3, List.all_cons, List.all_nil, case6SourceBlock50RowsPart3Item0, case6SourceBlock50RowsPart3Item1, case6SourceBlock50RowsPart3Item2, case6SourceBlock50RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart3 :
    case6RowsForBlock50Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart3Item0 (case6BoolAndTrue case6SourceBlock50KeysPart3Item1 (case6BoolAndTrue case6SourceBlock50KeysPart3Item2 (case6BoolAndTrue case6SourceBlock50KeysPart3Item3 rfl))))

theorem case6SourceBlock50RowsPart4Item0 : case6RowOk ((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart4Item0 : decide (((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134 (by decide))

theorem case6SourceBlock50RowsPart4Item1 : case6RowOk ((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry135 case6BEntryMem135
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart4Item1 : decide (((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry135 case6BEntryMem135 (by decide))

theorem case6SourceBlock50RowsPart4Item2 : case6RowOk ((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart4Item2 : decide (((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock50RowsPart4Item3 : case6RowOk ((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart4Item3 : decide (((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock50RowsPart4 : case6RowsForBlock50Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part4, List.all_cons, List.all_nil, case6SourceBlock50RowsPart4Item0, case6SourceBlock50RowsPart4Item1, case6SourceBlock50RowsPart4Item2, case6SourceBlock50RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart4 :
    case6RowsForBlock50Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart4Item0 (case6BoolAndTrue case6SourceBlock50KeysPart4Item1 (case6BoolAndTrue case6SourceBlock50KeysPart4Item2 (case6BoolAndTrue case6SourceBlock50KeysPart4Item3 rfl))))

theorem case6SourceBlock50RowsPart5Item0 : case6RowOk ((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart5Item0 : decide (((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock50RowsPart5Item1 : case6RowOk ((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart5Item1 : decide (((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock50RowsPart5Item2 : case6RowOk ((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart5Item2 : decide (((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140 (by decide))

theorem case6SourceBlock50RowsPart5Item3 : case6RowOk ((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry141 case6BEntryMem141
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart5Item3 : decide (((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry141 case6BEntryMem141 (by decide))

theorem case6SourceBlock50RowsPart5 : case6RowsForBlock50Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part5, List.all_cons, List.all_nil, case6SourceBlock50RowsPart5Item0, case6SourceBlock50RowsPart5Item1, case6SourceBlock50RowsPart5Item2, case6SourceBlock50RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart5 :
    case6RowsForBlock50Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart5Item0 (case6BoolAndTrue case6SourceBlock50KeysPart5Item1 (case6BoolAndTrue case6SourceBlock50KeysPart5Item2 (case6BoolAndTrue case6SourceBlock50KeysPart5Item3 rfl))))

theorem case6SourceBlock50RowsPart6Item0 : case6RowOk ((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart6Item0 : decide (((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock50RowsPart6Item1 : case6RowOk ((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart6Item1 : decide (((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock50RowsPart6Item2 : case6RowOk ((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart6Item2 : decide (((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144 (by decide))

theorem case6SourceBlock50RowsPart6Item3 : case6RowOk ((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry145 case6BEntryMem145
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart6Item3 : decide (((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry145 case6BEntryMem145 (by decide))

theorem case6SourceBlock50RowsPart6 : case6RowsForBlock50Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part6, List.all_cons, List.all_nil, case6SourceBlock50RowsPart6Item0, case6SourceBlock50RowsPart6Item1, case6SourceBlock50RowsPart6Item2, case6SourceBlock50RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart6 :
    case6RowsForBlock50Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart6Item0 (case6BoolAndTrue case6SourceBlock50KeysPart6Item1 (case6BoolAndTrue case6SourceBlock50KeysPart6Item2 (case6BoolAndTrue case6SourceBlock50KeysPart6Item3 rfl))))

theorem case6SourceBlock50RowsPart7Item0 : case6RowOk ((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart7Item0 : decide (((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146 (by decide))

theorem case6SourceBlock50RowsPart7Item1 : case6RowOk ((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry147 case6BEntryMem147
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart7Item1 : decide (((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry147 case6BEntryMem147 (by decide))

theorem case6SourceBlock50RowsPart7Item2 : case6RowOk ((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart7Item2 : decide (((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock50RowsPart7Item3 : case6RowOk ((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart7Item3 : decide (((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock50RowsPart7 : case6RowsForBlock50Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part7, List.all_cons, List.all_nil, case6SourceBlock50RowsPart7Item0, case6SourceBlock50RowsPart7Item1, case6SourceBlock50RowsPart7Item2, case6SourceBlock50RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart7 :
    case6RowsForBlock50Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart7Item0 (case6BoolAndTrue case6SourceBlock50KeysPart7Item1 (case6BoolAndTrue case6SourceBlock50KeysPart7Item2 (case6BoolAndTrue case6SourceBlock50KeysPart7Item3 rfl))))

theorem case6SourceBlock50RowsPart8Item0 : case6RowOk ((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart8Item0 : decide (((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock50RowsPart8Item1 : case6RowOk ((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart8Item1 : decide (((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151 (by decide))

theorem case6SourceBlock50RowsPart8Item2 : case6RowOk ((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart8Item2 : decide (((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152 (by decide))

theorem case6SourceBlock50RowsPart8Item3 : case6RowOk ((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart8Item3 : decide (((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153 (by decide))

theorem case6SourceBlock50RowsPart8 : case6RowsForBlock50Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part8, List.all_cons, List.all_nil, case6SourceBlock50RowsPart8Item0, case6SourceBlock50RowsPart8Item1, case6SourceBlock50RowsPart8Item2, case6SourceBlock50RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart8 :
    case6RowsForBlock50Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart8Item0 (case6BoolAndTrue case6SourceBlock50KeysPart8Item1 (case6BoolAndTrue case6SourceBlock50KeysPart8Item2 (case6BoolAndTrue case6SourceBlock50KeysPart8Item3 rfl))))

theorem case6SourceBlock50RowsPart9Item0 : case6RowOk ((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry154 case6BEntryMem154
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart9Item0 : decide (((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry154 case6BEntryMem154 (by decide))

theorem case6SourceBlock50RowsPart9Item1 : case6RowOk ((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart9Item1 : decide (((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock50RowsPart9Item2 : case6RowOk ((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart9Item2 : decide (((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156 (by decide))

theorem case6SourceBlock50RowsPart9Item3 : case6RowOk ((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart9Item3 : decide (((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157 (by decide))

theorem case6SourceBlock50RowsPart9 : case6RowsForBlock50Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part9, List.all_cons, List.all_nil, case6SourceBlock50RowsPart9Item0, case6SourceBlock50RowsPart9Item1, case6SourceBlock50RowsPart9Item2, case6SourceBlock50RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart9 :
    case6RowsForBlock50Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart9Item0 (case6BoolAndTrue case6SourceBlock50KeysPart9Item1 (case6BoolAndTrue case6SourceBlock50KeysPart9Item2 (case6BoolAndTrue case6SourceBlock50KeysPart9Item3 rfl))))

theorem case6SourceBlock50RowsPart10Item0 : case6RowOk ((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart10Item0 : decide (((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158 (by decide))

theorem case6SourceBlock50RowsPart10Item1 : case6RowOk ((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry159 case6BEntryMem159
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart10Item1 : decide (((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry159 case6BEntryMem159 (by decide))

theorem case6SourceBlock50RowsPart10Item2 : case6RowOk ((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart10Item2 : decide (((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160 (by decide))

theorem case6SourceBlock50RowsPart10Item3 : case6RowOk ((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart10Item3 : decide (((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161 (by decide))

theorem case6SourceBlock50RowsPart10 : case6RowsForBlock50Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part10, List.all_cons, List.all_nil, case6SourceBlock50RowsPart10Item0, case6SourceBlock50RowsPart10Item1, case6SourceBlock50RowsPart10Item2, case6SourceBlock50RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart10 :
    case6RowsForBlock50Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart10Item0 (case6BoolAndTrue case6SourceBlock50KeysPart10Item1 (case6BoolAndTrue case6SourceBlock50KeysPart10Item2 (case6BoolAndTrue case6SourceBlock50KeysPart10Item3 rfl))))

theorem case6SourceBlock50RowsPart11Item0 : case6RowOk ((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry162 case6BEntryMem162
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart11Item0 : decide (((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry162 case6BEntryMem162 (by decide))

theorem case6SourceBlock50RowsPart11Item1 : case6RowOk ((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry163 case6BEntryMem163
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart11Item1 : decide (((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry163 case6BEntryMem163 (by decide))

theorem case6SourceBlock50RowsPart11Item2 : case6RowOk ((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart11Item2 : decide (((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164 (by decide))

theorem case6SourceBlock50RowsPart11Item3 : case6RowOk ((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart11Item3 : decide (((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165 (by decide))

theorem case6SourceBlock50RowsPart11 : case6RowsForBlock50Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part11, List.all_cons, List.all_nil, case6SourceBlock50RowsPart11Item0, case6SourceBlock50RowsPart11Item1, case6SourceBlock50RowsPart11Item2, case6SourceBlock50RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart11 :
    case6RowsForBlock50Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart11Item0 (case6BoolAndTrue case6SourceBlock50KeysPart11Item1 (case6BoolAndTrue case6SourceBlock50KeysPart11Item2 (case6BoolAndTrue case6SourceBlock50KeysPart11Item3 rfl))))

theorem case6SourceBlock50RowsPart12Item0 : case6RowOk ((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart12Item0 : decide (((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166 (by decide))

theorem case6SourceBlock50RowsPart12Item1 : case6RowOk ((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry167 case6BEntryMem167
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart12Item1 : decide (((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry167 case6BEntryMem167 (by decide))

theorem case6SourceBlock50RowsPart12Item2 : case6RowOk ((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart12Item2 : decide (((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168 (by decide))

theorem case6SourceBlock50RowsPart12Item3 : case6RowOk ((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry169 case6BEntryMem169
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart12Item3 : decide (((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry169 case6BEntryMem169 (by decide))

theorem case6SourceBlock50RowsPart12 : case6RowsForBlock50Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part12, List.all_cons, List.all_nil, case6SourceBlock50RowsPart12Item0, case6SourceBlock50RowsPart12Item1, case6SourceBlock50RowsPart12Item2, case6SourceBlock50RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart12 :
    case6RowsForBlock50Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart12Item0 (case6BoolAndTrue case6SourceBlock50KeysPart12Item1 (case6BoolAndTrue case6SourceBlock50KeysPart12Item2 (case6BoolAndTrue case6SourceBlock50KeysPart12Item3 rfl))))

theorem case6SourceBlock50RowsPart13Item0 : case6RowOk ((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry170 case6BEntryMem170
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart13Item0 : decide (((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry170 case6BEntryMem170 (by decide))

theorem case6SourceBlock50RowsPart13Item1 : case6RowOk ((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart13Item1 : decide (((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171 (by decide))

theorem case6SourceBlock50RowsPart13Item2 : case6RowOk ((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart13Item2 : decide (((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172 (by decide))

theorem case6SourceBlock50RowsPart13Item3 : case6RowOk ((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry173 case6BEntryMem173
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart13Item3 : decide (((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry173 case6BEntryMem173 (by decide))

theorem case6SourceBlock50RowsPart13 : case6RowsForBlock50Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part13, List.all_cons, List.all_nil, case6SourceBlock50RowsPart13Item0, case6SourceBlock50RowsPart13Item1, case6SourceBlock50RowsPart13Item2, case6SourceBlock50RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart13 :
    case6RowsForBlock50Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart13Item0 (case6BoolAndTrue case6SourceBlock50KeysPart13Item1 (case6BoolAndTrue case6SourceBlock50KeysPart13Item2 (case6BoolAndTrue case6SourceBlock50KeysPart13Item3 rfl))))

theorem case6SourceBlock50RowsPart14Item0 : case6RowOk ((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry174 case6BEntryMem174
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart14Item0 : decide (((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry174 case6BEntryMem174 (by decide))

theorem case6SourceBlock50RowsPart14Item1 : case6RowOk ((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry175 case6BEntryMem175
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart14Item1 : decide (((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry175 case6BEntryMem175 (by decide))

theorem case6SourceBlock50RowsPart14Item2 : case6RowOk ((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry176 case6BEntryMem176
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart14Item2 : decide (((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry176 case6BEntryMem176 (by decide))

theorem case6SourceBlock50RowsPart14Item3 : case6RowOk ((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart14Item3 : decide (((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock50RowsPart14 : case6RowsForBlock50Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part14, List.all_cons, List.all_nil, case6SourceBlock50RowsPart14Item0, case6SourceBlock50RowsPart14Item1, case6SourceBlock50RowsPart14Item2, case6SourceBlock50RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart14 :
    case6RowsForBlock50Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart14Item0 (case6BoolAndTrue case6SourceBlock50KeysPart14Item1 (case6BoolAndTrue case6SourceBlock50KeysPart14Item2 (case6BoolAndTrue case6SourceBlock50KeysPart14Item3 rfl))))

theorem case6SourceBlock50RowsPart15Item0 : case6RowOk ((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart15Item0 : decide (((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock50RowsPart15Item1 : case6RowOk ((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart15Item1 : decide (((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock50RowsPart15Item2 : case6RowOk ((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart15Item2 : decide (((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock50RowsPart15Item3 : case6RowOk ((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart15Item3 : decide (((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock50RowsPart15 : case6RowsForBlock50Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part15, List.all_cons, List.all_nil, case6SourceBlock50RowsPart15Item0, case6SourceBlock50RowsPart15Item1, case6SourceBlock50RowsPart15Item2, case6SourceBlock50RowsPart15Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart15 :
    case6RowsForBlock50Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart15Item0 (case6BoolAndTrue case6SourceBlock50KeysPart15Item1 (case6BoolAndTrue case6SourceBlock50KeysPart15Item2 (case6BoolAndTrue case6SourceBlock50KeysPart15Item3 rfl))))

theorem case6SourceBlock50RowsPart16Item0 : case6RowOk ((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart16Item0 : decide (((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock50RowsPart16Item1 : case6RowOk ((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart16Item1 : decide (((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock50RowsPart16Item2 : case6RowOk ((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart16Item2 : decide (((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock50RowsPart16Item3 : case6RowOk ((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart16Item3 : decide (((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock50RowsPart16 : case6RowsForBlock50Part16.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part16, List.all_cons, List.all_nil, case6SourceBlock50RowsPart16Item0, case6SourceBlock50RowsPart16Item1, case6SourceBlock50RowsPart16Item2, case6SourceBlock50RowsPart16Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart16 :
    case6RowsForBlock50Part16.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart16Item0 (case6BoolAndTrue case6SourceBlock50KeysPart16Item1 (case6BoolAndTrue case6SourceBlock50KeysPart16Item2 (case6BoolAndTrue case6SourceBlock50KeysPart16Item3 rfl))))

theorem case6SourceBlock50RowsPart17Item0 : case6RowOk ((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart17Item0 : decide (((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock50RowsPart17Item1 : case6RowOk ((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart17Item1 : decide (((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock50RowsPart17Item2 : case6RowOk ((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (by decide +kernel)
theorem case6SourceBlock50KeysPart17Item2 : decide (((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock50RowsPart17 : case6RowsForBlock50Part17.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part17, List.all_cons, List.all_nil, case6SourceBlock50RowsPart17Item0, case6SourceBlock50RowsPart17Item1, case6SourceBlock50RowsPart17Item2, Bool.true_and]

theorem case6SourceBlock50KeysPart17 :
    case6RowsForBlock50Part17.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart17Item0 (case6BoolAndTrue case6SourceBlock50KeysPart17Item1 (case6BoolAndTrue case6SourceBlock50KeysPart17Item2 rfl)))

theorem case6SourceBlock50Rows :
    case6RangeCheck case6ActualBlockRowsOK 50 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock50.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock50 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock50RowsPart0 p hp

theorem case6SourceBlock50Keys :
    case6RangeCheck case6ActualBlockKeysOK 50 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock50.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock50 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock50KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
