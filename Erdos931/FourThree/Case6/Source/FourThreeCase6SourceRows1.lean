module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock1Enum :
    case6RangeCheck case6RowBlockCheck 1 1 = true := by decide +kernel

theorem case6SourceBlock1RowsPart0Item0 : case6RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart0Item0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock1RowsPart0Item1 : case6RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart0Item1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock1RowsPart0Item2 : case6RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart0Item2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock1RowsPart0Item3 : case6RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart0Item3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock1RowsPart0 : case6RowsForBlock1Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part0, List.all_cons, List.all_nil, case6SourceBlock1RowsPart0Item0, case6SourceBlock1RowsPart0Item1, case6SourceBlock1RowsPart0Item2, case6SourceBlock1RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart0 :
    case6RowsForBlock1Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart0Item0 (case6BoolAndTrue case6SourceBlock1KeysPart0Item1 (case6BoolAndTrue case6SourceBlock1KeysPart0Item2 (case6BoolAndTrue case6SourceBlock1KeysPart0Item3 rfl))))

theorem case6SourceBlock1RowsPart1Item0 : case6RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart1Item0 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock1RowsPart1Item1 : case6RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart1Item1 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock1RowsPart1Item2 : case6RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart1Item2 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock1RowsPart1Item3 : case6RowOk ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart1Item3 : decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7 (by decide))

theorem case6SourceBlock1RowsPart1 : case6RowsForBlock1Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part1, List.all_cons, List.all_nil, case6SourceBlock1RowsPart1Item0, case6SourceBlock1RowsPart1Item1, case6SourceBlock1RowsPart1Item2, case6SourceBlock1RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart1 :
    case6RowsForBlock1Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart1Item0 (case6BoolAndTrue case6SourceBlock1KeysPart1Item1 (case6BoolAndTrue case6SourceBlock1KeysPart1Item2 (case6BoolAndTrue case6SourceBlock1KeysPart1Item3 rfl))))

theorem case6SourceBlock1RowsPart2Item0 : case6RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart2Item0 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock1RowsPart2Item1 : case6RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart2Item1 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock1RowsPart2Item2 : case6RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart2Item2 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock1RowsPart2Item3 : case6RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart2Item3 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock1RowsPart2 : case6RowsForBlock1Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part2, List.all_cons, List.all_nil, case6SourceBlock1RowsPart2Item0, case6SourceBlock1RowsPart2Item1, case6SourceBlock1RowsPart2Item2, case6SourceBlock1RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart2 :
    case6RowsForBlock1Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart2Item0 (case6BoolAndTrue case6SourceBlock1KeysPart2Item1 (case6BoolAndTrue case6SourceBlock1KeysPart2Item2 (case6BoolAndTrue case6SourceBlock1KeysPart2Item3 rfl))))

theorem case6SourceBlock1RowsPart3Item0 : case6RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart3Item0 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock1RowsPart3Item1 : case6RowOk ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart3Item1 : decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15 (by decide))

theorem case6SourceBlock1RowsPart3Item2 : case6RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart3Item2 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock1RowsPart3Item3 : case6RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart3Item3 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock1RowsPart3 : case6RowsForBlock1Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part3, List.all_cons, List.all_nil, case6SourceBlock1RowsPart3Item0, case6SourceBlock1RowsPart3Item1, case6SourceBlock1RowsPart3Item2, case6SourceBlock1RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart3 :
    case6RowsForBlock1Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart3Item0 (case6BoolAndTrue case6SourceBlock1KeysPart3Item1 (case6BoolAndTrue case6SourceBlock1KeysPart3Item2 (case6BoolAndTrue case6SourceBlock1KeysPart3Item3 rfl))))

theorem case6SourceBlock1RowsPart4Item0 : case6RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart4Item0 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock1RowsPart4Item1 : case6RowOk ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart4Item1 : decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21 (by decide))

theorem case6SourceBlock1RowsPart4Item2 : case6RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart4Item2 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock1RowsPart4Item3 : case6RowOk ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart4Item3 : decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25 (by decide))

theorem case6SourceBlock1RowsPart4 : case6RowsForBlock1Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part4, List.all_cons, List.all_nil, case6SourceBlock1RowsPart4Item0, case6SourceBlock1RowsPart4Item1, case6SourceBlock1RowsPart4Item2, case6SourceBlock1RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart4 :
    case6RowsForBlock1Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart4Item0 (case6BoolAndTrue case6SourceBlock1KeysPart4Item1 (case6BoolAndTrue case6SourceBlock1KeysPart4Item2 (case6BoolAndTrue case6SourceBlock1KeysPart4Item3 rfl))))

theorem case6SourceBlock1RowsPart5Item0 : case6RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart5Item0 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock1RowsPart5Item1 : case6RowOk ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart5Item1 : decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock1RowsPart5Item2 : case6RowOk ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart5Item2 : decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock1RowsPart5Item3 : case6RowOk ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart5Item3 : decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock1RowsPart5 : case6RowsForBlock1Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part5, List.all_cons, List.all_nil, case6SourceBlock1RowsPart5Item0, case6SourceBlock1RowsPart5Item1, case6SourceBlock1RowsPart5Item2, case6SourceBlock1RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart5 :
    case6RowsForBlock1Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart5Item0 (case6BoolAndTrue case6SourceBlock1KeysPart5Item1 (case6BoolAndTrue case6SourceBlock1KeysPart5Item2 (case6BoolAndTrue case6SourceBlock1KeysPart5Item3 rfl))))

theorem case6SourceBlock1RowsPart6Item0 : case6RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart6Item0 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53 (by decide))

theorem case6SourceBlock1RowsPart6Item1 : case6RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart6Item1 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54 (by decide))

theorem case6SourceBlock1RowsPart6Item2 : case6RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart6Item2 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock1RowsPart6Item3 : case6RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart6Item3 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock1RowsPart6 : case6RowsForBlock1Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part6, List.all_cons, List.all_nil, case6SourceBlock1RowsPart6Item0, case6SourceBlock1RowsPart6Item1, case6SourceBlock1RowsPart6Item2, case6SourceBlock1RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart6 :
    case6RowsForBlock1Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart6Item0 (case6BoolAndTrue case6SourceBlock1KeysPart6Item1 (case6BoolAndTrue case6SourceBlock1KeysPart6Item2 (case6BoolAndTrue case6SourceBlock1KeysPart6Item3 rfl))))

theorem case6SourceBlock1RowsPart7Item0 : case6RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart7Item0 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock1RowsPart7Item1 : case6RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart7Item1 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock1RowsPart7Item2 : case6RowOk ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart7Item2 : decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock1RowsPart7Item3 : case6RowOk ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart7Item3 : decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock1RowsPart7 : case6RowsForBlock1Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part7, List.all_cons, List.all_nil, case6SourceBlock1RowsPart7Item0, case6SourceBlock1RowsPart7Item1, case6SourceBlock1RowsPart7Item2, case6SourceBlock1RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart7 :
    case6RowsForBlock1Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart7Item0 (case6BoolAndTrue case6SourceBlock1KeysPart7Item1 (case6BoolAndTrue case6SourceBlock1KeysPart7Item2 (case6BoolAndTrue case6SourceBlock1KeysPart7Item3 rfl))))

theorem case6SourceBlock1RowsPart8Item0 : case6RowOk ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart8Item0 : decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock1RowsPart8Item1 : case6RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart8Item1 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock1RowsPart8Item2 : case6RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart8Item2 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock1RowsPart8Item3 : case6RowOk ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart8Item3 : decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock1RowsPart8 : case6RowsForBlock1Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part8, List.all_cons, List.all_nil, case6SourceBlock1RowsPart8Item0, case6SourceBlock1RowsPart8Item1, case6SourceBlock1RowsPart8Item2, case6SourceBlock1RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart8 :
    case6RowsForBlock1Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart8Item0 (case6BoolAndTrue case6SourceBlock1KeysPart8Item1 (case6BoolAndTrue case6SourceBlock1KeysPart8Item2 (case6BoolAndTrue case6SourceBlock1KeysPart8Item3 rfl))))

theorem case6SourceBlock1RowsPart9Item0 : case6RowOk ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart9Item0 : decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock1RowsPart9Item1 : case6RowOk ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart9Item1 : decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock1RowsPart9Item2 : case6RowOk ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart9Item2 : decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock1RowsPart9Item3 : case6RowOk ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart9Item3 : decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock1RowsPart9 : case6RowsForBlock1Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part9, List.all_cons, List.all_nil, case6SourceBlock1RowsPart9Item0, case6SourceBlock1RowsPart9Item1, case6SourceBlock1RowsPart9Item2, case6SourceBlock1RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart9 :
    case6RowsForBlock1Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart9Item0 (case6BoolAndTrue case6SourceBlock1KeysPart9Item1 (case6BoolAndTrue case6SourceBlock1KeysPart9Item2 (case6BoolAndTrue case6SourceBlock1KeysPart9Item3 rfl))))

theorem case6SourceBlock1RowsPart10Item0 : case6RowOk ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart10Item0 : decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock1RowsPart10Item1 : case6RowOk ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart10Item1 : decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock1RowsPart10Item2 : case6RowOk ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart10Item2 : decide (((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock1RowsPart10Item3 : case6RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (by decide +kernel)
theorem case6SourceBlock1KeysPart10Item3 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock1RowsPart10 : case6RowsForBlock1Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part10, List.all_cons, List.all_nil, case6SourceBlock1RowsPart10Item0, case6SourceBlock1RowsPart10Item1, case6SourceBlock1RowsPart10Item2, case6SourceBlock1RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart10 :
    case6RowsForBlock1Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart10Item0 (case6BoolAndTrue case6SourceBlock1KeysPart10Item1 (case6BoolAndTrue case6SourceBlock1KeysPart10Item2 (case6BoolAndTrue case6SourceBlock1KeysPart10Item3 rfl))))

theorem case6SourceBlock1Rows :
    case6RangeCheck case6ActualBlockRowsOK 1 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock1.all case6RowOk) = true
  simp only [case6RowsForBlock1,List.all_append]
  exact (case6BoolAndTrue case6SourceBlock1RowsPart0 (case6BoolAndTrue case6SourceBlock1RowsPart1 (case6BoolAndTrue case6SourceBlock1RowsPart2 (case6BoolAndTrue case6SourceBlock1RowsPart3 (case6BoolAndTrue case6SourceBlock1RowsPart4 (case6BoolAndTrue case6SourceBlock1RowsPart5 (case6BoolAndTrue case6SourceBlock1RowsPart6 (case6BoolAndTrue case6SourceBlock1RowsPart7 (case6BoolAndTrue case6SourceBlock1RowsPart8 (case6BoolAndTrue case6SourceBlock1RowsPart9 case6SourceBlock1RowsPart10))))))))))

theorem case6SourceBlock1Keys :
    case6RangeCheck case6ActualBlockKeysOK 1 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  simp only [case6RowsForBlock1,List.all_append]
  exact (case6BoolAndTrue case6SourceBlock1KeysPart0 (case6BoolAndTrue case6SourceBlock1KeysPart1 (case6BoolAndTrue case6SourceBlock1KeysPart2 (case6BoolAndTrue case6SourceBlock1KeysPart3 (case6BoolAndTrue case6SourceBlock1KeysPart4 (case6BoolAndTrue case6SourceBlock1KeysPart5 (case6BoolAndTrue case6SourceBlock1KeysPart6 (case6BoolAndTrue case6SourceBlock1KeysPart7 (case6BoolAndTrue case6SourceBlock1KeysPart8 (case6BoolAndTrue case6SourceBlock1KeysPart9 case6SourceBlock1KeysPart10))))))))))

end Conjectures.Erdos.P931.FourThree
