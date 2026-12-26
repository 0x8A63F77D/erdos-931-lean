module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock1Enum :
    case7RangeCheck case7RowBlockCheck 1 1 = true := by decide +kernel

theorem case7SourceBlock1RowsPart0Item0 : case7RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart0Item0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock1RowsPart0Item1 : case7RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart0Item1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock1RowsPart0Item2 : case7RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart0Item2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock1RowsPart0Item3 : case7RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart0Item3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock1RowsPart0 : case7RowsForBlock1Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part0, List.all_cons, List.all_nil, case7SourceBlock1RowsPart0Item0, case7SourceBlock1RowsPart0Item1, case7SourceBlock1RowsPart0Item2, case7SourceBlock1RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart0 :
    case7RowsForBlock1Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart0Item0 (case7BoolAndTrue case7SourceBlock1KeysPart0Item1 (case7BoolAndTrue case7SourceBlock1KeysPart0Item2 (case7BoolAndTrue case7SourceBlock1KeysPart0Item3 rfl))))

theorem case7SourceBlock1RowsPart1Item0 : case7RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart1Item0 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock1RowsPart1Item1 : case7RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart1Item1 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock1RowsPart1Item2 : case7RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart1Item2 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock1RowsPart1Item3 : case7RowOk ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart1Item3 : decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7 (by decide))

theorem case7SourceBlock1RowsPart1 : case7RowsForBlock1Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part1, List.all_cons, List.all_nil, case7SourceBlock1RowsPart1Item0, case7SourceBlock1RowsPart1Item1, case7SourceBlock1RowsPart1Item2, case7SourceBlock1RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart1 :
    case7RowsForBlock1Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart1Item0 (case7BoolAndTrue case7SourceBlock1KeysPart1Item1 (case7BoolAndTrue case7SourceBlock1KeysPart1Item2 (case7BoolAndTrue case7SourceBlock1KeysPart1Item3 rfl))))

theorem case7SourceBlock1RowsPart2Item0 : case7RowOk ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart2Item0 : decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8 (by decide))

theorem case7SourceBlock1RowsPart2Item1 : case7RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart2Item1 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock1RowsPart2Item2 : case7RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart2Item2 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock1RowsPart2Item3 : case7RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart2Item3 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock1RowsPart2 : case7RowsForBlock1Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part2, List.all_cons, List.all_nil, case7SourceBlock1RowsPart2Item0, case7SourceBlock1RowsPart2Item1, case7SourceBlock1RowsPart2Item2, case7SourceBlock1RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart2 :
    case7RowsForBlock1Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart2Item0 (case7BoolAndTrue case7SourceBlock1KeysPart2Item1 (case7BoolAndTrue case7SourceBlock1KeysPart2Item2 (case7BoolAndTrue case7SourceBlock1KeysPart2Item3 rfl))))

theorem case7SourceBlock1RowsPart3Item0 : case7RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart3Item0 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock1RowsPart3Item1 : case7RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart3Item1 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock1RowsPart3Item2 : case7RowOk ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart3Item2 : decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16 (by decide))

theorem case7SourceBlock1RowsPart3Item3 : case7RowOk ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart3Item3 : decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17 (by decide))

theorem case7SourceBlock1RowsPart3 : case7RowsForBlock1Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part3, List.all_cons, List.all_nil, case7SourceBlock1RowsPart3Item0, case7SourceBlock1RowsPart3Item1, case7SourceBlock1RowsPart3Item2, case7SourceBlock1RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart3 :
    case7RowsForBlock1Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart3Item0 (case7BoolAndTrue case7SourceBlock1KeysPart3Item1 (case7BoolAndTrue case7SourceBlock1KeysPart3Item2 (case7BoolAndTrue case7SourceBlock1KeysPart3Item3 rfl))))

theorem case7SourceBlock1RowsPart4Item0 : case7RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart4Item0 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock1RowsPart4Item1 : case7RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart4Item1 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock1RowsPart4Item2 : case7RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart4Item2 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock1RowsPart4Item3 : case7RowOk ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart4Item3 : decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23 (by decide))

theorem case7SourceBlock1RowsPart4 : case7RowsForBlock1Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part4, List.all_cons, List.all_nil, case7SourceBlock1RowsPart4Item0, case7SourceBlock1RowsPart4Item1, case7SourceBlock1RowsPart4Item2, case7SourceBlock1RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart4 :
    case7RowsForBlock1Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart4Item0 (case7BoolAndTrue case7SourceBlock1KeysPart4Item1 (case7BoolAndTrue case7SourceBlock1KeysPart4Item2 (case7BoolAndTrue case7SourceBlock1KeysPart4Item3 rfl))))

theorem case7SourceBlock1RowsPart5Item0 : case7RowOk ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart5Item0 : decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24 (by decide))

theorem case7SourceBlock1RowsPart5Item1 : case7RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart5Item1 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock1RowsPart5Item2 : case7RowOk ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart5Item2 : decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28 (by decide))

theorem case7SourceBlock1RowsPart5Item3 : case7RowOk ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart5Item3 : decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29 (by decide))

theorem case7SourceBlock1RowsPart5 : case7RowsForBlock1Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part5, List.all_cons, List.all_nil, case7SourceBlock1RowsPart5Item0, case7SourceBlock1RowsPart5Item1, case7SourceBlock1RowsPart5Item2, case7SourceBlock1RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart5 :
    case7RowsForBlock1Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart5Item0 (case7BoolAndTrue case7SourceBlock1KeysPart5Item1 (case7BoolAndTrue case7SourceBlock1KeysPart5Item2 (case7BoolAndTrue case7SourceBlock1KeysPart5Item3 rfl))))

theorem case7SourceBlock1RowsPart6Item0 : case7RowOk ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart6Item0 : decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32 (by decide))

theorem case7SourceBlock1RowsPart6Item1 : case7RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart6Item1 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock1RowsPart6Item2 : case7RowOk ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart6Item2 : decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock1RowsPart6Item3 : case7RowOk ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart6Item3 : decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38 (by decide))

theorem case7SourceBlock1RowsPart6 : case7RowsForBlock1Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part6, List.all_cons, List.all_nil, case7SourceBlock1RowsPart6Item0, case7SourceBlock1RowsPart6Item1, case7SourceBlock1RowsPart6Item2, case7SourceBlock1RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart6 :
    case7RowsForBlock1Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart6Item0 (case7BoolAndTrue case7SourceBlock1KeysPart6Item1 (case7BoolAndTrue case7SourceBlock1KeysPart6Item2 (case7BoolAndTrue case7SourceBlock1KeysPart6Item3 rfl))))

theorem case7SourceBlock1RowsPart7Item0 : case7RowOk ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart7Item0 : decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43 (by decide))

theorem case7SourceBlock1RowsPart7Item1 : case7RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart7Item1 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56 (by decide))

theorem case7SourceBlock1RowsPart7Item2 : case7RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry57 case7BEntryMem57
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart7Item2 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry57 case7BEntryMem57 (by decide))

theorem case7SourceBlock1RowsPart7Item3 : case7RowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry58 case7BEntryMem58
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart7Item3 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry58 case7BEntryMem58 (by decide))

theorem case7SourceBlock1RowsPart7 : case7RowsForBlock1Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part7, List.all_cons, List.all_nil, case7SourceBlock1RowsPart7Item0, case7SourceBlock1RowsPart7Item1, case7SourceBlock1RowsPart7Item2, case7SourceBlock1RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart7 :
    case7RowsForBlock1Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart7Item0 (case7BoolAndTrue case7SourceBlock1KeysPart7Item1 (case7BoolAndTrue case7SourceBlock1KeysPart7Item2 (case7BoolAndTrue case7SourceBlock1KeysPart7Item3 rfl))))

theorem case7SourceBlock1RowsPart8Item0 : case7RowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry61 case7BEntryMem61
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart8Item0 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry61 case7BEntryMem61 (by decide))

theorem case7SourceBlock1RowsPart8Item1 : case7RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart8Item1 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock1RowsPart8Item2 : case7RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart8Item2 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock1RowsPart8Item3 : case7RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart8Item3 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock1RowsPart8 : case7RowsForBlock1Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part8, List.all_cons, List.all_nil, case7SourceBlock1RowsPart8Item0, case7SourceBlock1RowsPart8Item1, case7SourceBlock1RowsPart8Item2, case7SourceBlock1RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart8 :
    case7RowsForBlock1Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart8Item0 (case7BoolAndTrue case7SourceBlock1KeysPart8Item1 (case7BoolAndTrue case7SourceBlock1KeysPart8Item2 (case7BoolAndTrue case7SourceBlock1KeysPart8Item3 rfl))))

theorem case7SourceBlock1RowsPart9Item0 : case7RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart9Item0 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock1RowsPart9Item1 : case7RowOk ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart9Item1 : decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock1RowsPart9Item2 : case7RowOk ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart9Item2 : decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock1RowsPart9Item3 : case7RowOk ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart9Item3 : decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock1RowsPart9 : case7RowsForBlock1Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part9, List.all_cons, List.all_nil, case7SourceBlock1RowsPart9Item0, case7SourceBlock1RowsPart9Item1, case7SourceBlock1RowsPart9Item2, case7SourceBlock1RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart9 :
    case7RowsForBlock1Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart9Item0 (case7BoolAndTrue case7SourceBlock1KeysPart9Item1 (case7BoolAndTrue case7SourceBlock1KeysPart9Item2 (case7BoolAndTrue case7SourceBlock1KeysPart9Item3 rfl))))

theorem case7SourceBlock1RowsPart10Item0 : case7RowOk ((1,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart10Item0 : decide (((1,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock1RowsPart10Item1 : case7RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart10Item1 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock1RowsPart10Item2 : case7RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart10Item2 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock1RowsPart10Item3 : case7RowOk ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart10Item3 : decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock1RowsPart10 : case7RowsForBlock1Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part10, List.all_cons, List.all_nil, case7SourceBlock1RowsPart10Item0, case7SourceBlock1RowsPart10Item1, case7SourceBlock1RowsPart10Item2, case7SourceBlock1RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart10 :
    case7RowsForBlock1Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart10Item0 (case7BoolAndTrue case7SourceBlock1KeysPart10Item1 (case7BoolAndTrue case7SourceBlock1KeysPart10Item2 (case7BoolAndTrue case7SourceBlock1KeysPart10Item3 rfl))))

theorem case7SourceBlock1RowsPart11Item0 : case7RowOk ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart11Item0 : decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock1RowsPart11Item1 : case7RowOk ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart11Item1 : decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock1RowsPart11Item2 : case7RowOk ((1,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart11Item2 : decide (((1,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock1RowsPart11Item3 : case7RowOk ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart11Item3 : decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock1RowsPart11 : case7RowsForBlock1Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part11, List.all_cons, List.all_nil, case7SourceBlock1RowsPart11Item0, case7SourceBlock1RowsPart11Item1, case7SourceBlock1RowsPart11Item2, case7SourceBlock1RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart11 :
    case7RowsForBlock1Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart11Item0 (case7BoolAndTrue case7SourceBlock1KeysPart11Item1 (case7BoolAndTrue case7SourceBlock1KeysPart11Item2 (case7BoolAndTrue case7SourceBlock1KeysPart11Item3 rfl))))

theorem case7SourceBlock1RowsPart12Item0 : case7RowOk ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart12Item0 : decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock1RowsPart12Item1 : case7RowOk ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart12Item1 : decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock1RowsPart12Item2 : case7RowOk ((1,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart12Item2 : decide (((1,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock1RowsPart12Item3 : case7RowOk ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart12Item3 : decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock1RowsPart12 : case7RowsForBlock1Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part12, List.all_cons, List.all_nil, case7SourceBlock1RowsPart12Item0, case7SourceBlock1RowsPart12Item1, case7SourceBlock1RowsPart12Item2, case7SourceBlock1RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart12 :
    case7RowsForBlock1Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart12Item0 (case7BoolAndTrue case7SourceBlock1KeysPart12Item1 (case7BoolAndTrue case7SourceBlock1KeysPart12Item2 (case7BoolAndTrue case7SourceBlock1KeysPart12Item3 rfl))))

theorem case7SourceBlock1RowsPart13Item0 : case7RowOk ((1,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart13Item0 : decide (((1,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock1RowsPart13Item1 : case7RowOk ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart13Item1 : decide (((1,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock1RowsPart13Item2 : case7RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart13Item2 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock1RowsPart13Item3 : case7RowOk ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87
    (by decide) (by decide +kernel)
theorem case7SourceBlock1KeysPart13Item3 : decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87 (by decide))

theorem case7SourceBlock1RowsPart13 : case7RowsForBlock1Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock1Part13, List.all_cons, List.all_nil, case7SourceBlock1RowsPart13Item0, case7SourceBlock1RowsPart13Item1, case7SourceBlock1RowsPart13Item2, case7SourceBlock1RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock1KeysPart13 :
    case7RowsForBlock1Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock1KeysPart13Item0 (case7BoolAndTrue case7SourceBlock1KeysPart13Item1 (case7BoolAndTrue case7SourceBlock1KeysPart13Item2 (case7BoolAndTrue case7SourceBlock1KeysPart13Item3 rfl))))

theorem case7SourceBlock1Rows :
    case7RangeCheck case7ActualBlockRowsOK 1 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock1.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock1RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock1RowsPart0 p hp

theorem case7SourceBlock1Keys :
    case7RangeCheck case7ActualBlockKeysOK 1 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock1KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock1KeysPart0 p hp


theorem case7SourceBlock2Enum :
    case7RangeCheck case7RowBlockCheck 2 1 = true := by decide +kernel

theorem case7SourceBlock2RowsPart0Item0 : case7RowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart0Item0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock2RowsPart0Item1 : case7RowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart0Item1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock2RowsPart0Item2 : case7RowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart0Item2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock2RowsPart0Item3 : case7RowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart0Item3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock2RowsPart0 : case7RowsForBlock2Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part0, List.all_cons, List.all_nil, case7SourceBlock2RowsPart0Item0, case7SourceBlock2RowsPart0Item1, case7SourceBlock2RowsPart0Item2, case7SourceBlock2RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart0 :
    case7RowsForBlock2Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart0Item0 (case7BoolAndTrue case7SourceBlock2KeysPart0Item1 (case7BoolAndTrue case7SourceBlock2KeysPart0Item2 (case7BoolAndTrue case7SourceBlock2KeysPart0Item3 rfl))))

theorem case7SourceBlock2RowsPart1Item0 : case7RowOk ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart1Item0 : decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock2RowsPart1Item1 : case7RowOk ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart1Item1 : decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock2RowsPart1Item2 : case7RowOk ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart1Item2 : decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock2RowsPart1Item3 : case7RowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart1Item3 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock2RowsPart1 : case7RowsForBlock2Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part1, List.all_cons, List.all_nil, case7SourceBlock2RowsPart1Item0, case7SourceBlock2RowsPart1Item1, case7SourceBlock2RowsPart1Item2, case7SourceBlock2RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart1 :
    case7RowsForBlock2Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart1Item0 (case7BoolAndTrue case7SourceBlock2KeysPart1Item1 (case7BoolAndTrue case7SourceBlock2KeysPart1Item2 (case7BoolAndTrue case7SourceBlock2KeysPart1Item3 rfl))))

theorem case7SourceBlock2RowsPart2Item0 : case7RowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart2Item0 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock2RowsPart2Item1 : case7RowOk ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart2Item1 : decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock2RowsPart2Item2 : case7RowOk ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart2Item2 : decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock2RowsPart2Item3 : case7RowOk ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart2Item3 : decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock2RowsPart2 : case7RowsForBlock2Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part2, List.all_cons, List.all_nil, case7SourceBlock2RowsPart2Item0, case7SourceBlock2RowsPart2Item1, case7SourceBlock2RowsPart2Item2, case7SourceBlock2RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart2 :
    case7RowsForBlock2Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart2Item0 (case7BoolAndTrue case7SourceBlock2KeysPart2Item1 (case7BoolAndTrue case7SourceBlock2KeysPart2Item2 (case7BoolAndTrue case7SourceBlock2KeysPart2Item3 rfl))))

theorem case7SourceBlock2RowsPart3Item0 : case7RowOk ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart3Item0 : decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock2RowsPart3Item1 : case7RowOk ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart3Item1 : decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock2RowsPart3Item2 : case7RowOk ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart3Item2 : decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock2RowsPart3Item3 : case7RowOk ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart3Item3 : decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock2RowsPart3 : case7RowsForBlock2Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part3, List.all_cons, List.all_nil, case7SourceBlock2RowsPart3Item0, case7SourceBlock2RowsPart3Item1, case7SourceBlock2RowsPart3Item2, case7SourceBlock2RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart3 :
    case7RowsForBlock2Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart3Item0 (case7BoolAndTrue case7SourceBlock2KeysPart3Item1 (case7BoolAndTrue case7SourceBlock2KeysPart3Item2 (case7BoolAndTrue case7SourceBlock2KeysPart3Item3 rfl))))

theorem case7SourceBlock2RowsPart4Item0 : case7RowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart4Item0 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56 (by decide))

theorem case7SourceBlock2RowsPart4Item1 : case7RowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart4Item1 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock2RowsPart4Item2 : case7RowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart4Item2 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock2RowsPart4Item3 : case7RowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart4Item3 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock2RowsPart4 : case7RowsForBlock2Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part4, List.all_cons, List.all_nil, case7SourceBlock2RowsPart4Item0, case7SourceBlock2RowsPart4Item1, case7SourceBlock2RowsPart4Item2, case7SourceBlock2RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart4 :
    case7RowsForBlock2Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart4Item0 (case7BoolAndTrue case7SourceBlock2KeysPart4Item1 (case7BoolAndTrue case7SourceBlock2KeysPart4Item2 (case7BoolAndTrue case7SourceBlock2KeysPart4Item3 rfl))))

theorem case7SourceBlock2RowsPart5Item0 : case7RowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart5Item0 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock2RowsPart5Item1 : case7RowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart5Item1 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock2RowsPart5Item2 : case7RowOk ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart5Item2 : decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock2RowsPart5Item3 : case7RowOk ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart5Item3 : decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock2RowsPart5 : case7RowsForBlock2Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part5, List.all_cons, List.all_nil, case7SourceBlock2RowsPart5Item0, case7SourceBlock2RowsPart5Item1, case7SourceBlock2RowsPart5Item2, case7SourceBlock2RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart5 :
    case7RowsForBlock2Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart5Item0 (case7BoolAndTrue case7SourceBlock2KeysPart5Item1 (case7BoolAndTrue case7SourceBlock2KeysPart5Item2 (case7BoolAndTrue case7SourceBlock2KeysPart5Item3 rfl))))

theorem case7SourceBlock2RowsPart6Item0 : case7RowOk ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart6Item0 : decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock2RowsPart6Item1 : case7RowOk ((2,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart6Item1 : decide (((2,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock2RowsPart6Item2 : case7RowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart6Item2 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock2RowsPart6Item3 : case7RowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart6Item3 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock2RowsPart6 : case7RowsForBlock2Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part6, List.all_cons, List.all_nil, case7SourceBlock2RowsPart6Item0, case7SourceBlock2RowsPart6Item1, case7SourceBlock2RowsPart6Item2, case7SourceBlock2RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart6 :
    case7RowsForBlock2Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart6Item0 (case7BoolAndTrue case7SourceBlock2KeysPart6Item1 (case7BoolAndTrue case7SourceBlock2KeysPart6Item2 (case7BoolAndTrue case7SourceBlock2KeysPart6Item3 rfl))))

theorem case7SourceBlock2RowsPart7Item0 : case7RowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart7Item0 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock2RowsPart7Item1 : case7RowOk ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart7Item1 : decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock2RowsPart7Item2 : case7RowOk ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart7Item2 : decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock2RowsPart7Item3 : case7RowOk ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart7Item3 : decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock2RowsPart7 : case7RowsForBlock2Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part7, List.all_cons, List.all_nil, case7SourceBlock2RowsPart7Item0, case7SourceBlock2RowsPart7Item1, case7SourceBlock2RowsPart7Item2, case7SourceBlock2RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart7 :
    case7RowsForBlock2Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart7Item0 (case7BoolAndTrue case7SourceBlock2KeysPart7Item1 (case7BoolAndTrue case7SourceBlock2KeysPart7Item2 (case7BoolAndTrue case7SourceBlock2KeysPart7Item3 rfl))))

theorem case7SourceBlock2RowsPart8Item0 : case7RowOk ((2,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart8Item0 : decide (((2,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock2RowsPart8Item1 : case7RowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart8Item1 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock2RowsPart8Item2 : case7RowOk ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart8Item2 : decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock2RowsPart8Item3 : case7RowOk ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart8Item3 : decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock2RowsPart8 : case7RowsForBlock2Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part8, List.all_cons, List.all_nil, case7SourceBlock2RowsPart8Item0, case7SourceBlock2RowsPart8Item1, case7SourceBlock2RowsPart8Item2, case7SourceBlock2RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart8 :
    case7RowsForBlock2Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart8Item0 (case7BoolAndTrue case7SourceBlock2KeysPart8Item1 (case7BoolAndTrue case7SourceBlock2KeysPart8Item2 (case7BoolAndTrue case7SourceBlock2KeysPart8Item3 rfl))))

theorem case7SourceBlock2RowsPart9Item0 : case7RowOk ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart9Item0 : decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock2RowsPart9Item1 : case7RowOk ((2,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart9Item1 : decide (((2,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock2RowsPart9Item2 : case7RowOk ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart9Item2 : decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock2RowsPart9Item3 : case7RowOk ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart9Item3 : decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock2RowsPart9 : case7RowsForBlock2Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part9, List.all_cons, List.all_nil, case7SourceBlock2RowsPart9Item0, case7SourceBlock2RowsPart9Item1, case7SourceBlock2RowsPart9Item2, case7SourceBlock2RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart9 :
    case7RowsForBlock2Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart9Item0 (case7BoolAndTrue case7SourceBlock2KeysPart9Item1 (case7BoolAndTrue case7SourceBlock2KeysPart9Item2 (case7BoolAndTrue case7SourceBlock2KeysPart9Item3 rfl))))

theorem case7SourceBlock2RowsPart10Item0 : case7RowOk ((2,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart10Item0 : decide (((2,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock2RowsPart10Item1 : case7RowOk ((2,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart10Item1 : decide (((2,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock2RowsPart10Item2 : case7RowOk ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart10Item2 : decide (((2,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock2RowsPart10Item3 : case7RowOk ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart10Item3 : decide (((2,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock2RowsPart10 : case7RowsForBlock2Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part10, List.all_cons, List.all_nil, case7SourceBlock2RowsPart10Item0, case7SourceBlock2RowsPart10Item1, case7SourceBlock2RowsPart10Item2, case7SourceBlock2RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart10 :
    case7RowsForBlock2Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart10Item0 (case7BoolAndTrue case7SourceBlock2KeysPart10Item1 (case7BoolAndTrue case7SourceBlock2KeysPart10Item2 (case7BoolAndTrue case7SourceBlock2KeysPart10Item3 rfl))))

theorem case7SourceBlock2RowsPart11Item0 : case7RowOk ((2,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart11Item0 : decide (((2,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock2RowsPart11Item1 : case7RowOk ((2,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart11Item1 : decide (((2,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock2RowsPart11Item2 : case7RowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart11Item2 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock2RowsPart11Item3 : case7RowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart11Item3 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87 (by decide))

theorem case7SourceBlock2RowsPart11 : case7RowsForBlock2Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part11, List.all_cons, List.all_nil, case7SourceBlock2RowsPart11Item0, case7SourceBlock2RowsPart11Item1, case7SourceBlock2RowsPart11Item2, case7SourceBlock2RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock2KeysPart11 :
    case7RowsForBlock2Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart11Item0 (case7BoolAndTrue case7SourceBlock2KeysPart11Item1 (case7BoolAndTrue case7SourceBlock2KeysPart11Item2 (case7BoolAndTrue case7SourceBlock2KeysPart11Item3 rfl))))

theorem case7SourceBlock2RowsPart12Item0 : case7RowOk ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart12Item0 : decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96 (by decide))

theorem case7SourceBlock2RowsPart12Item1 : case7RowOk ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97
    (by decide) (by decide +kernel)
theorem case7SourceBlock2KeysPart12Item1 : decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97 (by decide))

theorem case7SourceBlock2RowsPart12 : case7RowsForBlock2Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock2Part12, List.all_cons, List.all_nil, case7SourceBlock2RowsPart12Item0, case7SourceBlock2RowsPart12Item1, Bool.true_and]

theorem case7SourceBlock2KeysPart12 :
    case7RowsForBlock2Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock2KeysPart12Item0 (case7BoolAndTrue case7SourceBlock2KeysPart12Item1 rfl))

theorem case7SourceBlock2Rows :
    case7RangeCheck case7ActualBlockRowsOK 2 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock2.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock2RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock2RowsPart0 p hp

theorem case7SourceBlock2Keys :
    case7RangeCheck case7ActualBlockKeysOK 2 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock2KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock2KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
