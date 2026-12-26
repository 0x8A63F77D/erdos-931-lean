module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock15Enum :
    case6RangeCheck case6RowBlockCheck 15 1 = true := by decide +kernel

theorem case6SourceBlock15RowsPart0Item0 : case6RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart0Item0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock15RowsPart0Item1 : case6RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart0Item1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock15RowsPart0Item2 : case6RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart0Item2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock15RowsPart0Item3 : case6RowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart0Item3 : decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock15RowsPart0 : case6RowsForBlock15Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part0, List.all_cons, List.all_nil, case6SourceBlock15RowsPart0Item0, case6SourceBlock15RowsPart0Item1, case6SourceBlock15RowsPart0Item2, case6SourceBlock15RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart0 :
    case6RowsForBlock15Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart0Item0 (case6BoolAndTrue case6SourceBlock15KeysPart0Item1 (case6BoolAndTrue case6SourceBlock15KeysPart0Item2 (case6BoolAndTrue case6SourceBlock15KeysPart0Item3 rfl))))

theorem case6SourceBlock15RowsPart1Item0 : case6RowOk ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart1Item0 : decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock15RowsPart1Item1 : case6RowOk ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart1Item1 : decide (((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock15RowsPart1Item2 : case6RowOk ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart1Item2 : decide (((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock15RowsPart1Item3 : case6RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart1Item3 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock15RowsPart1 : case6RowsForBlock15Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part1, List.all_cons, List.all_nil, case6SourceBlock15RowsPart1Item0, case6SourceBlock15RowsPart1Item1, case6SourceBlock15RowsPart1Item2, case6SourceBlock15RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart1 :
    case6RowsForBlock15Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart1Item0 (case6BoolAndTrue case6SourceBlock15KeysPart1Item1 (case6BoolAndTrue case6SourceBlock15KeysPart1Item2 (case6BoolAndTrue case6SourceBlock15KeysPart1Item3 rfl))))

theorem case6SourceBlock15RowsPart2Item0 : case6RowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart2Item0 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock15RowsPart2Item1 : case6RowOk ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart2Item1 : decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock15RowsPart2Item2 : case6RowOk ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart2Item2 : decide (((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock15RowsPart2Item3 : case6RowOk ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart2Item3 : decide (((15,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock15RowsPart2 : case6RowsForBlock15Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part2, List.all_cons, List.all_nil, case6SourceBlock15RowsPart2Item0, case6SourceBlock15RowsPart2Item1, case6SourceBlock15RowsPart2Item2, case6SourceBlock15RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart2 :
    case6RowsForBlock15Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart2Item0 (case6BoolAndTrue case6SourceBlock15KeysPart2Item1 (case6BoolAndTrue case6SourceBlock15KeysPart2Item2 (case6BoolAndTrue case6SourceBlock15KeysPart2Item3 rfl))))

theorem case6SourceBlock15RowsPart3Item0 : case6RowOk ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart3Item0 : decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock15RowsPart3Item1 : case6RowOk ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart3Item1 : decide (((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock15RowsPart3Item2 : case6RowOk ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart3Item2 : decide (((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock15RowsPart3Item3 : case6RowOk ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart3Item3 : decide (((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock15RowsPart3 : case6RowsForBlock15Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part3, List.all_cons, List.all_nil, case6SourceBlock15RowsPart3Item0, case6SourceBlock15RowsPart3Item1, case6SourceBlock15RowsPart3Item2, case6SourceBlock15RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart3 :
    case6RowsForBlock15Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart3Item0 (case6BoolAndTrue case6SourceBlock15KeysPart3Item1 (case6BoolAndTrue case6SourceBlock15KeysPart3Item2 (case6BoolAndTrue case6SourceBlock15KeysPart3Item3 rfl))))

theorem case6SourceBlock15RowsPart4Item0 : case6RowOk ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart4Item0 : decide (((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock15RowsPart4Item1 : case6RowOk ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart4Item1 : decide (((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock15RowsPart4Item2 : case6RowOk ((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart4Item2 : decide (((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock15RowsPart4Item3 : case6RowOk ((15,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart4Item3 : decide (((15,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33 (by decide))

theorem case6SourceBlock15RowsPart4 : case6RowsForBlock15Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part4, List.all_cons, List.all_nil, case6SourceBlock15RowsPart4Item0, case6SourceBlock15RowsPart4Item1, case6SourceBlock15RowsPart4Item2, case6SourceBlock15RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart4 :
    case6RowsForBlock15Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart4Item0 (case6BoolAndTrue case6SourceBlock15KeysPart4Item1 (case6BoolAndTrue case6SourceBlock15KeysPart4Item2 (case6BoolAndTrue case6SourceBlock15KeysPart4Item3 rfl))))

theorem case6SourceBlock15RowsPart5Item0 : case6RowOk ((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart5Item0 : decide (((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock15RowsPart5Item1 : case6RowOk ((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart5Item1 : decide (((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38 (by decide))

theorem case6SourceBlock15RowsPart5Item2 : case6RowOk ((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart5Item2 : decide (((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46 (by decide))

theorem case6SourceBlock15RowsPart5Item3 : case6RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart5Item3 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock15RowsPart5 : case6RowsForBlock15Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part5, List.all_cons, List.all_nil, case6SourceBlock15RowsPart5Item0, case6SourceBlock15RowsPart5Item1, case6SourceBlock15RowsPart5Item2, case6SourceBlock15RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart5 :
    case6RowsForBlock15Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart5Item0 (case6BoolAndTrue case6SourceBlock15KeysPart5Item1 (case6BoolAndTrue case6SourceBlock15KeysPart5Item2 (case6BoolAndTrue case6SourceBlock15KeysPart5Item3 rfl))))

theorem case6SourceBlock15RowsPart6Item0 : case6RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart6Item0 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock15RowsPart6Item1 : case6RowOk ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart6Item1 : decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock15RowsPart6Item2 : case6RowOk ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock15KeysPart6Item2 : decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock15RowsPart6 : case6RowsForBlock15Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part6, List.all_cons, List.all_nil, case6SourceBlock15RowsPart6Item0, case6SourceBlock15RowsPart6Item1, case6SourceBlock15RowsPart6Item2, Bool.true_and]

theorem case6SourceBlock15KeysPart6 :
    case6RowsForBlock15Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart6Item0 (case6BoolAndTrue case6SourceBlock15KeysPart6Item1 (case6BoolAndTrue case6SourceBlock15KeysPart6Item2 rfl)))

theorem case6SourceBlock15Rows :
    case6RangeCheck case6ActualBlockRowsOK 15 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock15.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock15RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock15RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock15RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock15RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock15RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock15RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock15RowsPart0 p hp

theorem case6SourceBlock15Keys :
    case6RangeCheck case6ActualBlockKeysOK 15 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock15KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock15KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock15KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock15KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock15KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock15KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock15KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
