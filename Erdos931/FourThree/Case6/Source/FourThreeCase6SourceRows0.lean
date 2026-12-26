module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock0Enum :
    case6RangeCheck case6RowBlockCheck 0 1 = true := by decide +kernel

theorem case6SourceBlock0RowsPart0Item0 : case6RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart0Item0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock0RowsPart0Item1 : case6RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart0Item1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock0RowsPart0Item2 : case6RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart0Item2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock0RowsPart0Item3 : case6RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart0Item3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock0RowsPart0 : case6RowsForBlock0Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part0, List.all_cons, List.all_nil, case6SourceBlock0RowsPart0Item0, case6SourceBlock0RowsPart0Item1, case6SourceBlock0RowsPart0Item2, case6SourceBlock0RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart0 :
    case6RowsForBlock0Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart0Item0 (case6BoolAndTrue case6SourceBlock0KeysPart0Item1 (case6BoolAndTrue case6SourceBlock0KeysPart0Item2 (case6BoolAndTrue case6SourceBlock0KeysPart0Item3 rfl))))

theorem case6SourceBlock0RowsPart1Item0 : case6RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart1Item0 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock0RowsPart1Item1 : case6RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart1Item1 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock0RowsPart1Item2 : case6RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart1Item2 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock0RowsPart1Item3 : case6RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart1Item3 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7 (by decide))

theorem case6SourceBlock0RowsPart1 : case6RowsForBlock0Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part1, List.all_cons, List.all_nil, case6SourceBlock0RowsPart1Item0, case6SourceBlock0RowsPart1Item1, case6SourceBlock0RowsPart1Item2, case6SourceBlock0RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart1 :
    case6RowsForBlock0Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart1Item0 (case6BoolAndTrue case6SourceBlock0KeysPart1Item1 (case6BoolAndTrue case6SourceBlock0KeysPart1Item2 (case6BoolAndTrue case6SourceBlock0KeysPart1Item3 rfl))))

theorem case6SourceBlock0RowsPart2Item0 : case6RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry8 case6BEntryMem8
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart2Item0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry8 case6BEntryMem8 (by decide))

theorem case6SourceBlock0RowsPart2Item1 : case6RowOk ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry9 case6BEntryMem9
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart2Item1 : decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry9 case6BEntryMem9 (by decide))

theorem case6SourceBlock0RowsPart2Item2 : case6RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart2Item2 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock0RowsPart2Item3 : case6RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart2Item3 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock0RowsPart2 : case6RowsForBlock0Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part2, List.all_cons, List.all_nil, case6SourceBlock0RowsPart2Item0, case6SourceBlock0RowsPart2Item1, case6SourceBlock0RowsPart2Item2, case6SourceBlock0RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart2 :
    case6RowsForBlock0Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart2Item0 (case6BoolAndTrue case6SourceBlock0KeysPart2Item1 (case6BoolAndTrue case6SourceBlock0KeysPart2Item2 (case6BoolAndTrue case6SourceBlock0KeysPart2Item3 rfl))))

theorem case6SourceBlock0RowsPart3Item0 : case6RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart3Item0 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock0RowsPart3Item1 : case6RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart3Item1 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock0RowsPart3Item2 : case6RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart3Item2 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock0RowsPart3Item3 : case6RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart3Item3 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15 (by decide))

theorem case6SourceBlock0RowsPart3 : case6RowsForBlock0Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part3, List.all_cons, List.all_nil, case6SourceBlock0RowsPart3Item0, case6SourceBlock0RowsPart3Item1, case6SourceBlock0RowsPart3Item2, case6SourceBlock0RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart3 :
    case6RowsForBlock0Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart3Item0 (case6BoolAndTrue case6SourceBlock0KeysPart3Item1 (case6BoolAndTrue case6SourceBlock0KeysPart3Item2 (case6BoolAndTrue case6SourceBlock0KeysPart3Item3 rfl))))

theorem case6SourceBlock0RowsPart4Item0 : case6RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry16 case6BEntryMem16
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart4Item0 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry16 case6BEntryMem16 (by decide))

theorem case6SourceBlock0RowsPart4Item1 : case6RowOk ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry17 case6BEntryMem17
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart4Item1 : decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry17 case6BEntryMem17 (by decide))

theorem case6SourceBlock0RowsPart4Item2 : case6RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart4Item2 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock0RowsPart4Item3 : case6RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart4Item3 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock0RowsPart4 : case6RowsForBlock0Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part4, List.all_cons, List.all_nil, case6SourceBlock0RowsPart4Item0, case6SourceBlock0RowsPart4Item1, case6SourceBlock0RowsPart4Item2, case6SourceBlock0RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart4 :
    case6RowsForBlock0Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart4Item0 (case6BoolAndTrue case6SourceBlock0KeysPart4Item1 (case6BoolAndTrue case6SourceBlock0KeysPart4Item2 (case6BoolAndTrue case6SourceBlock0KeysPart4Item3 rfl))))

theorem case6SourceBlock0RowsPart5Item0 : case6RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart5Item0 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock0RowsPart5Item1 : case6RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart5Item1 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21 (by decide))

theorem case6SourceBlock0RowsPart5Item2 : case6RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry22 case6BEntryMem22
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart5Item2 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry22 case6BEntryMem22 (by decide))

theorem case6SourceBlock0RowsPart5Item3 : case6RowOk ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry23 case6BEntryMem23
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart5Item3 : decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry23 case6BEntryMem23 (by decide))

theorem case6SourceBlock0RowsPart5 : case6RowsForBlock0Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part5, List.all_cons, List.all_nil, case6SourceBlock0RowsPart5Item0, case6SourceBlock0RowsPart5Item1, case6SourceBlock0RowsPart5Item2, case6SourceBlock0RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart5 :
    case6RowsForBlock0Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart5Item0 (case6BoolAndTrue case6SourceBlock0KeysPart5Item1 (case6BoolAndTrue case6SourceBlock0KeysPart5Item2 (case6BoolAndTrue case6SourceBlock0KeysPart5Item3 rfl))))

theorem case6SourceBlock0RowsPart6Item0 : case6RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart6Item0 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock0RowsPart6Item1 : case6RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart6Item1 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25 (by decide))

theorem case6SourceBlock0RowsPart6Item2 : case6RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry26 case6BEntryMem26
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart6Item2 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry26 case6BEntryMem26 (by decide))

theorem case6SourceBlock0RowsPart6Item3 : case6RowOk ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry27 case6BEntryMem27
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart6Item3 : decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry27 case6BEntryMem27 (by decide))

theorem case6SourceBlock0RowsPart6 : case6RowsForBlock0Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part6, List.all_cons, List.all_nil, case6SourceBlock0RowsPart6Item0, case6SourceBlock0RowsPart6Item1, case6SourceBlock0RowsPart6Item2, case6SourceBlock0RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart6 :
    case6RowsForBlock0Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart6Item0 (case6BoolAndTrue case6SourceBlock0KeysPart6Item1 (case6BoolAndTrue case6SourceBlock0KeysPart6Item2 (case6BoolAndTrue case6SourceBlock0KeysPart6Item3 rfl))))

theorem case6SourceBlock0RowsPart7Item0 : case6RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry28 case6BEntryMem28
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart7Item0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry28 case6BEntryMem28 (by decide))

theorem case6SourceBlock0RowsPart7Item1 : case6RowOk ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry29 case6BEntryMem29
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart7Item1 : decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry29 case6BEntryMem29 (by decide))

theorem case6SourceBlock0RowsPart7Item2 : case6RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart7Item2 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock0RowsPart7Item3 : case6RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart7Item3 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock0RowsPart7 : case6RowsForBlock0Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part7, List.all_cons, List.all_nil, case6SourceBlock0RowsPart7Item0, case6SourceBlock0RowsPart7Item1, case6SourceBlock0RowsPart7Item2, case6SourceBlock0RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart7 :
    case6RowsForBlock0Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart7Item0 (case6BoolAndTrue case6SourceBlock0KeysPart7Item1 (case6BoolAndTrue case6SourceBlock0KeysPart7Item2 (case6BoolAndTrue case6SourceBlock0KeysPart7Item3 rfl))))

theorem case6SourceBlock0RowsPart8Item0 : case6RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart8Item0 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock0RowsPart8Item1 : case6RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart8Item1 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33 (by decide))

theorem case6SourceBlock0RowsPart8Item2 : case6RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart8Item2 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34 (by decide))

theorem case6SourceBlock0RowsPart8Item3 : case6RowOk ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry35 case6BEntryMem35
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart8Item3 : decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry35 case6BEntryMem35 (by decide))

theorem case6SourceBlock0RowsPart8 : case6RowsForBlock0Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part8, List.all_cons, List.all_nil, case6SourceBlock0RowsPart8Item0, case6SourceBlock0RowsPart8Item1, case6SourceBlock0RowsPart8Item2, case6SourceBlock0RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart8 :
    case6RowsForBlock0Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart8Item0 (case6BoolAndTrue case6SourceBlock0KeysPart8Item1 (case6BoolAndTrue case6SourceBlock0KeysPart8Item2 (case6BoolAndTrue case6SourceBlock0KeysPart8Item3 rfl))))

theorem case6SourceBlock0RowsPart9Item0 : case6RowOk ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry36 case6BEntryMem36
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart9Item0 : decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry36 case6BEntryMem36 (by decide))

theorem case6SourceBlock0RowsPart9Item1 : case6RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart9Item1 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock0RowsPart9Item2 : case6RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart9Item2 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38 (by decide))

theorem case6SourceBlock0RowsPart9Item3 : case6RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart9Item3 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39 (by decide))

theorem case6SourceBlock0RowsPart9 : case6RowsForBlock0Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part9, List.all_cons, List.all_nil, case6SourceBlock0RowsPart9Item0, case6SourceBlock0RowsPart9Item1, case6SourceBlock0RowsPart9Item2, case6SourceBlock0RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart9 :
    case6RowsForBlock0Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart9Item0 (case6BoolAndTrue case6SourceBlock0KeysPart9Item1 (case6BoolAndTrue case6SourceBlock0KeysPart9Item2 (case6BoolAndTrue case6SourceBlock0KeysPart9Item3 rfl))))

theorem case6SourceBlock0RowsPart10Item0 : case6RowOk ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry40 case6BEntryMem40
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart10Item0 : decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry40 case6BEntryMem40 (by decide))

theorem case6SourceBlock0RowsPart10Item1 : case6RowOk ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry41 case6BEntryMem41
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart10Item1 : decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry41 case6BEntryMem41 (by decide))

theorem case6SourceBlock0RowsPart10Item2 : case6RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart10Item2 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42 (by decide))

theorem case6SourceBlock0RowsPart10Item3 : case6RowOk ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry43 case6BEntryMem43
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart10Item3 : decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry43 case6BEntryMem43 (by decide))

theorem case6SourceBlock0RowsPart10 : case6RowsForBlock0Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part10, List.all_cons, List.all_nil, case6SourceBlock0RowsPart10Item0, case6SourceBlock0RowsPart10Item1, case6SourceBlock0RowsPart10Item2, case6SourceBlock0RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart10 :
    case6RowsForBlock0Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart10Item0 (case6BoolAndTrue case6SourceBlock0KeysPart10Item1 (case6BoolAndTrue case6SourceBlock0KeysPart10Item2 (case6BoolAndTrue case6SourceBlock0KeysPart10Item3 rfl))))

theorem case6SourceBlock0RowsPart11Item0 : case6RowOk ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry44 case6BEntryMem44
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart11Item0 : decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry44 case6BEntryMem44 (by decide))

theorem case6SourceBlock0RowsPart11Item1 : case6RowOk ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry45 case6BEntryMem45
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart11Item1 : decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry45 case6BEntryMem45 (by decide))

theorem case6SourceBlock0RowsPart11Item2 : case6RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart11Item2 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46 (by decide))

theorem case6SourceBlock0RowsPart11Item3 : case6RowOk ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart11Item3 : decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47 (by decide))

theorem case6SourceBlock0RowsPart11 : case6RowsForBlock0Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part11, List.all_cons, List.all_nil, case6SourceBlock0RowsPart11Item0, case6SourceBlock0RowsPart11Item1, case6SourceBlock0RowsPart11Item2, case6SourceBlock0RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart11 :
    case6RowsForBlock0Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart11Item0 (case6BoolAndTrue case6SourceBlock0KeysPart11Item1 (case6BoolAndTrue case6SourceBlock0KeysPart11Item2 (case6BoolAndTrue case6SourceBlock0KeysPart11Item3 rfl))))

theorem case6SourceBlock0RowsPart12Item0 : case6RowOk ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry48 case6BEntryMem48
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart12Item0 : decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry48 case6BEntryMem48 (by decide))

theorem case6SourceBlock0RowsPart12Item1 : case6RowOk ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry49 case6BEntryMem49
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart12Item1 : decide (((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry49 case6BEntryMem49 (by decide))

theorem case6SourceBlock0RowsPart12Item2 : case6RowOk ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry50 case6BEntryMem50
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart12Item2 : decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry50 case6BEntryMem50 (by decide))

theorem case6SourceBlock0RowsPart12Item3 : case6RowOk ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry51 case6BEntryMem51
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart12Item3 : decide (((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry51 case6BEntryMem51 (by decide))

theorem case6SourceBlock0RowsPart12 : case6RowsForBlock0Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part12, List.all_cons, List.all_nil, case6SourceBlock0RowsPart12Item0, case6SourceBlock0RowsPart12Item1, case6SourceBlock0RowsPart12Item2, case6SourceBlock0RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart12 :
    case6RowsForBlock0Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart12Item0 (case6BoolAndTrue case6SourceBlock0KeysPart12Item1 (case6BoolAndTrue case6SourceBlock0KeysPart12Item2 (case6BoolAndTrue case6SourceBlock0KeysPart12Item3 rfl))))

theorem case6SourceBlock0RowsPart13Item0 : case6RowOk ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry52 case6BEntryMem52
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart13Item0 : decide (((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry52 case6BEntryMem52 (by decide))

theorem case6SourceBlock0RowsPart13Item1 : case6RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart13Item1 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53 (by decide))

theorem case6SourceBlock0RowsPart13Item2 : case6RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart13Item2 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54 (by decide))

theorem case6SourceBlock0RowsPart13Item3 : case6RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry55 case6BEntryMem55
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart13Item3 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry55 case6BEntryMem55 (by decide))

theorem case6SourceBlock0RowsPart13 : case6RowsForBlock0Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part13, List.all_cons, List.all_nil, case6SourceBlock0RowsPart13Item0, case6SourceBlock0RowsPart13Item1, case6SourceBlock0RowsPart13Item2, case6SourceBlock0RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart13 :
    case6RowsForBlock0Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart13Item0 (case6BoolAndTrue case6SourceBlock0KeysPart13Item1 (case6BoolAndTrue case6SourceBlock0KeysPart13Item2 (case6BoolAndTrue case6SourceBlock0KeysPart13Item3 rfl))))

theorem case6SourceBlock0RowsPart14Item0 : case6RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry56 case6BEntryMem56
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart14Item0 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry56 case6BEntryMem56 (by decide))

theorem case6SourceBlock0RowsPart14Item1 : case6RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry57 case6BEntryMem57
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart14Item1 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry57 case6BEntryMem57 (by decide))

theorem case6SourceBlock0RowsPart14Item2 : case6RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry58 case6BEntryMem58
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart14Item2 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry58 case6BEntryMem58 (by decide))

theorem case6SourceBlock0RowsPart14Item3 : case6RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart14Item3 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock0RowsPart14 : case6RowsForBlock0Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part14, List.all_cons, List.all_nil, case6SourceBlock0RowsPart14Item0, case6SourceBlock0RowsPart14Item1, case6SourceBlock0RowsPart14Item2, case6SourceBlock0RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart14 :
    case6RowsForBlock0Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart14Item0 (case6BoolAndTrue case6SourceBlock0KeysPart14Item1 (case6BoolAndTrue case6SourceBlock0KeysPart14Item2 (case6BoolAndTrue case6SourceBlock0KeysPart14Item3 rfl))))

theorem case6SourceBlock0RowsPart15Item0 : case6RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart15Item0 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock0RowsPart15Item1 : case6RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart15Item1 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock0RowsPart15Item2 : case6RowOk ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart15Item2 : decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock0RowsPart15Item3 : case6RowOk ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart15Item3 : decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock0RowsPart15 : case6RowsForBlock0Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part15, List.all_cons, List.all_nil, case6SourceBlock0RowsPart15Item0, case6SourceBlock0RowsPart15Item1, case6SourceBlock0RowsPart15Item2, case6SourceBlock0RowsPart15Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart15 :
    case6RowsForBlock0Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart15Item0 (case6BoolAndTrue case6SourceBlock0KeysPart15Item1 (case6BoolAndTrue case6SourceBlock0KeysPart15Item2 (case6BoolAndTrue case6SourceBlock0KeysPart15Item3 rfl))))

theorem case6SourceBlock0RowsPart16Item0 : case6RowOk ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart16Item0 : decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock0RowsPart16Item1 : case6RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart16Item1 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock0RowsPart16Item2 : case6RowOk ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart16Item2 : decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock0RowsPart16Item3 : case6RowOk ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart16Item3 : decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock0RowsPart16 : case6RowsForBlock0Part16.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part16, List.all_cons, List.all_nil, case6SourceBlock0RowsPart16Item0, case6SourceBlock0RowsPart16Item1, case6SourceBlock0RowsPart16Item2, case6SourceBlock0RowsPart16Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart16 :
    case6RowsForBlock0Part16.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart16Item0 (case6BoolAndTrue case6SourceBlock0KeysPart16Item1 (case6BoolAndTrue case6SourceBlock0KeysPart16Item2 (case6BoolAndTrue case6SourceBlock0KeysPart16Item3 rfl))))

theorem case6SourceBlock0RowsPart17Item0 : case6RowOk ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart17Item0 : decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock0RowsPart17Item1 : case6RowOk ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart17Item1 : decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock0RowsPart17Item2 : case6RowOk ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock0KeysPart17Item2 : decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock0RowsPart17 : case6RowsForBlock0Part17.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part17, List.all_cons, List.all_nil, case6SourceBlock0RowsPart17Item0, case6SourceBlock0RowsPart17Item1, case6SourceBlock0RowsPart17Item2, Bool.true_and]

theorem case6SourceBlock0KeysPart17 :
    case6RowsForBlock0Part17.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart17Item0 (case6BoolAndTrue case6SourceBlock0KeysPart17Item1 (case6BoolAndTrue case6SourceBlock0KeysPart17Item2 rfl)))

theorem case6SourceBlock0Rows :
    case6RangeCheck case6ActualBlockRowsOK 0 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock0.all case6RowOk) = true
  simp only [case6RowsForBlock0,List.all_append]
  exact (case6BoolAndTrue case6SourceBlock0RowsPart0 (case6BoolAndTrue case6SourceBlock0RowsPart1 (case6BoolAndTrue case6SourceBlock0RowsPart2 (case6BoolAndTrue case6SourceBlock0RowsPart3 (case6BoolAndTrue case6SourceBlock0RowsPart4 (case6BoolAndTrue case6SourceBlock0RowsPart5 (case6BoolAndTrue case6SourceBlock0RowsPart6 (case6BoolAndTrue case6SourceBlock0RowsPart7 (case6BoolAndTrue case6SourceBlock0RowsPart8 (case6BoolAndTrue case6SourceBlock0RowsPart9 (case6BoolAndTrue case6SourceBlock0RowsPart10 (case6BoolAndTrue case6SourceBlock0RowsPart11 (case6BoolAndTrue case6SourceBlock0RowsPart12 (case6BoolAndTrue case6SourceBlock0RowsPart13 (case6BoolAndTrue case6SourceBlock0RowsPart14 (case6BoolAndTrue case6SourceBlock0RowsPart15 (case6BoolAndTrue case6SourceBlock0RowsPart16 case6SourceBlock0RowsPart17)))))))))))))))))

theorem case6SourceBlock0Keys :
    case6RangeCheck case6ActualBlockKeysOK 0 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  simp only [case6RowsForBlock0,List.all_append]
  exact (case6BoolAndTrue case6SourceBlock0KeysPart0 (case6BoolAndTrue case6SourceBlock0KeysPart1 (case6BoolAndTrue case6SourceBlock0KeysPart2 (case6BoolAndTrue case6SourceBlock0KeysPart3 (case6BoolAndTrue case6SourceBlock0KeysPart4 (case6BoolAndTrue case6SourceBlock0KeysPart5 (case6BoolAndTrue case6SourceBlock0KeysPart6 (case6BoolAndTrue case6SourceBlock0KeysPart7 (case6BoolAndTrue case6SourceBlock0KeysPart8 (case6BoolAndTrue case6SourceBlock0KeysPart9 (case6BoolAndTrue case6SourceBlock0KeysPart10 (case6BoolAndTrue case6SourceBlock0KeysPart11 (case6BoolAndTrue case6SourceBlock0KeysPart12 (case6BoolAndTrue case6SourceBlock0KeysPart13 (case6BoolAndTrue case6SourceBlock0KeysPart14 (case6BoolAndTrue case6SourceBlock0KeysPart15 (case6BoolAndTrue case6SourceBlock0KeysPart16 case6SourceBlock0KeysPart17)))))))))))))))))

end Conjectures.Erdos.P931.FourThree
