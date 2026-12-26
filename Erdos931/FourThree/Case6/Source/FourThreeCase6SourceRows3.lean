module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock3Enum :
    case6RangeCheck case6RowBlockCheck 3 1 = true := by decide +kernel

theorem case6SourceBlock3RowsPart0Item0 : case6RowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart0Item0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock3RowsPart0Item1 : case6RowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart0Item1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock3RowsPart0Item2 : case6RowOk ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart0Item2 : decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock3RowsPart0Item3 : case6RowOk ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart0Item3 : decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock3RowsPart0 : case6RowsForBlock3Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part0, List.all_cons, List.all_nil, case6SourceBlock3RowsPart0Item0, case6SourceBlock3RowsPart0Item1, case6SourceBlock3RowsPart0Item2, case6SourceBlock3RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart0 :
    case6RowsForBlock3Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart0Item0 (case6BoolAndTrue case6SourceBlock3KeysPart0Item1 (case6BoolAndTrue case6SourceBlock3KeysPart0Item2 (case6BoolAndTrue case6SourceBlock3KeysPart0Item3 rfl))))

theorem case6SourceBlock3RowsPart1Item0 : case6RowOk ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart1Item0 : decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock3RowsPart1Item1 : case6RowOk ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart1Item1 : decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock3RowsPart1Item2 : case6RowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart1Item2 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock3RowsPart1Item3 : case6RowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart1Item3 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock3RowsPart1 : case6RowsForBlock3Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part1, List.all_cons, List.all_nil, case6SourceBlock3RowsPart1Item0, case6SourceBlock3RowsPart1Item1, case6SourceBlock3RowsPart1Item2, case6SourceBlock3RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart1 :
    case6RowsForBlock3Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart1Item0 (case6BoolAndTrue case6SourceBlock3KeysPart1Item1 (case6BoolAndTrue case6SourceBlock3KeysPart1Item2 (case6BoolAndTrue case6SourceBlock3KeysPart1Item3 rfl))))

theorem case6SourceBlock3RowsPart2Item0 : case6RowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart2Item0 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock3RowsPart2Item1 : case6RowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart2Item1 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock3RowsPart2Item2 : case6RowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart2Item2 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock3RowsPart2Item3 : case6RowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart2Item3 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock3RowsPart2 : case6RowsForBlock3Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part2, List.all_cons, List.all_nil, case6SourceBlock3RowsPart2Item0, case6SourceBlock3RowsPart2Item1, case6SourceBlock3RowsPart2Item2, case6SourceBlock3RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart2 :
    case6RowsForBlock3Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart2Item0 (case6BoolAndTrue case6SourceBlock3KeysPart2Item1 (case6BoolAndTrue case6SourceBlock3KeysPart2Item2 (case6BoolAndTrue case6SourceBlock3KeysPart2Item3 rfl))))

theorem case6SourceBlock3RowsPart3Item0 : case6RowOk ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart3Item0 : decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock3RowsPart3Item1 : case6RowOk ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart3Item1 : decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock3RowsPart3Item2 : case6RowOk ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart3Item2 : decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85 (by decide))

theorem case6SourceBlock3RowsPart3Item3 : case6RowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart3Item3 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock3RowsPart3 : case6RowsForBlock3Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part3, List.all_cons, List.all_nil, case6SourceBlock3RowsPart3Item0, case6SourceBlock3RowsPart3Item1, case6SourceBlock3RowsPart3Item2, case6SourceBlock3RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart3 :
    case6RowsForBlock3Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart3Item0 (case6BoolAndTrue case6SourceBlock3KeysPart3Item1 (case6BoolAndTrue case6SourceBlock3KeysPart3Item2 (case6BoolAndTrue case6SourceBlock3KeysPart3Item3 rfl))))

theorem case6SourceBlock3RowsPart4Item0 : case6RowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart4Item0 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock3RowsPart4Item1 : case6RowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart4Item1 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock3RowsPart4Item2 : case6RowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart4Item2 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock3RowsPart4Item3 : case6RowOk ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart4Item3 : decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock3RowsPart4 : case6RowsForBlock3Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part4, List.all_cons, List.all_nil, case6SourceBlock3RowsPart4Item0, case6SourceBlock3RowsPart4Item1, case6SourceBlock3RowsPart4Item2, case6SourceBlock3RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart4 :
    case6RowsForBlock3Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart4Item0 (case6BoolAndTrue case6SourceBlock3KeysPart4Item1 (case6BoolAndTrue case6SourceBlock3KeysPart4Item2 (case6BoolAndTrue case6SourceBlock3KeysPart4Item3 rfl))))

theorem case6SourceBlock3RowsPart5Item0 : case6RowOk ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart5Item0 : decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock3RowsPart5Item1 : case6RowOk ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart5Item1 : decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86 (by decide))

theorem case6SourceBlock3RowsPart5Item2 : case6RowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart5Item2 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock3RowsPart5Item3 : case6RowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart5Item3 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock3RowsPart5 : case6RowsForBlock3Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part5, List.all_cons, List.all_nil, case6SourceBlock3RowsPart5Item0, case6SourceBlock3RowsPart5Item1, case6SourceBlock3RowsPart5Item2, case6SourceBlock3RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart5 :
    case6RowsForBlock3Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart5Item0 (case6BoolAndTrue case6SourceBlock3KeysPart5Item1 (case6BoolAndTrue case6SourceBlock3KeysPart5Item2 (case6BoolAndTrue case6SourceBlock3KeysPart5Item3 rfl))))

theorem case6SourceBlock3RowsPart6Item0 : case6RowOk ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart6Item0 : decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock3RowsPart6Item1 : case6RowOk ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart6Item1 : decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock3RowsPart6Item2 : case6RowOk ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart6Item2 : decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87 (by decide))

theorem case6SourceBlock3RowsPart6Item3 : case6RowOk ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart6Item3 : decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock3RowsPart6 : case6RowsForBlock3Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part6, List.all_cons, List.all_nil, case6SourceBlock3RowsPart6Item0, case6SourceBlock3RowsPart6Item1, case6SourceBlock3RowsPart6Item2, case6SourceBlock3RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart6 :
    case6RowsForBlock3Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart6Item0 (case6BoolAndTrue case6SourceBlock3KeysPart6Item1 (case6BoolAndTrue case6SourceBlock3KeysPart6Item2 (case6BoolAndTrue case6SourceBlock3KeysPart6Item3 rfl))))

theorem case6SourceBlock3RowsPart7Item0 : case6RowOk ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart7Item0 : decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock3RowsPart7Item1 : case6RowOk ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart7Item1 : decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88 (by decide))

theorem case6SourceBlock3RowsPart7Item2 : case6RowOk ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart7Item2 : decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89 (by decide))

theorem case6SourceBlock3RowsPart7Item3 : case6RowOk ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart7Item3 : decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock3RowsPart7 : case6RowsForBlock3Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part7, List.all_cons, List.all_nil, case6SourceBlock3RowsPart7Item0, case6SourceBlock3RowsPart7Item1, case6SourceBlock3RowsPart7Item2, case6SourceBlock3RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart7 :
    case6RowsForBlock3Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart7Item0 (case6BoolAndTrue case6SourceBlock3KeysPart7Item1 (case6BoolAndTrue case6SourceBlock3KeysPart7Item2 (case6BoolAndTrue case6SourceBlock3KeysPart7Item3 rfl))))

theorem case6SourceBlock3RowsPart8Item0 : case6RowOk ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart8Item0 : decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock3RowsPart8Item1 : case6RowOk ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart8Item1 : decide (((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock3RowsPart8Item2 : case6RowOk ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart8Item2 : decide (((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock3RowsPart8Item3 : case6RowOk ((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart8Item3 : decide (((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock3RowsPart8 : case6RowsForBlock3Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part8, List.all_cons, List.all_nil, case6SourceBlock3RowsPart8Item0, case6SourceBlock3RowsPart8Item1, case6SourceBlock3RowsPart8Item2, case6SourceBlock3RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart8 :
    case6RowsForBlock3Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart8Item0 (case6BoolAndTrue case6SourceBlock3KeysPart8Item1 (case6BoolAndTrue case6SourceBlock3KeysPart8Item2 (case6BoolAndTrue case6SourceBlock3KeysPart8Item3 rfl))))

theorem case6SourceBlock3RowsPart9Item0 : case6RowOk ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart9Item0 : decide (((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock3RowsPart9Item1 : case6RowOk ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart9Item1 : decide (((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock3RowsPart9Item2 : case6RowOk ((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart9Item2 : decide (((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93 (by decide))

theorem case6SourceBlock3RowsPart9Item3 : case6RowOk ((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart9Item3 : decide (((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock3RowsPart9 : case6RowsForBlock3Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part9, List.all_cons, List.all_nil, case6SourceBlock3RowsPart9Item0, case6SourceBlock3RowsPart9Item1, case6SourceBlock3RowsPart9Item2, case6SourceBlock3RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart9 :
    case6RowsForBlock3Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart9Item0 (case6BoolAndTrue case6SourceBlock3KeysPart9Item1 (case6BoolAndTrue case6SourceBlock3KeysPart9Item2 (case6BoolAndTrue case6SourceBlock3KeysPart9Item3 rfl))))

theorem case6SourceBlock3RowsPart10Item0 : case6RowOk ((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart10Item0 : decide (((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock3RowsPart10Item1 : case6RowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart10Item1 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock3RowsPart10Item2 : case6RowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart10Item2 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84 (by decide))

theorem case6SourceBlock3RowsPart10Item3 : case6RowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart10Item3 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96 (by decide))

theorem case6SourceBlock3RowsPart10 : case6RowsForBlock3Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part10, List.all_cons, List.all_nil, case6SourceBlock3RowsPart10Item0, case6SourceBlock3RowsPart10Item1, case6SourceBlock3RowsPart10Item2, case6SourceBlock3RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart10 :
    case6RowsForBlock3Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart10Item0 (case6BoolAndTrue case6SourceBlock3KeysPart10Item1 (case6BoolAndTrue case6SourceBlock3KeysPart10Item2 (case6BoolAndTrue case6SourceBlock3KeysPart10Item3 rfl))))

theorem case6SourceBlock3RowsPart11Item0 : case6RowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97
    (by decide) (by decide +kernel)
theorem case6SourceBlock3KeysPart11Item0 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97 (by decide))

theorem case6SourceBlock3RowsPart11 : case6RowsForBlock3Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part11, List.all_cons, List.all_nil, case6SourceBlock3RowsPart11Item0, Bool.true_and]

theorem case6SourceBlock3KeysPart11 :
    case6RowsForBlock3Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart11Item0 rfl)

theorem case6SourceBlock3Rows :
    case6RangeCheck case6ActualBlockRowsOK 3 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock3.all case6RowOk) = true
  simp only [case6RowsForBlock3,List.all_append]
  exact (case6BoolAndTrue case6SourceBlock3RowsPart0 (case6BoolAndTrue case6SourceBlock3RowsPart1 (case6BoolAndTrue case6SourceBlock3RowsPart2 (case6BoolAndTrue case6SourceBlock3RowsPart3 (case6BoolAndTrue case6SourceBlock3RowsPart4 (case6BoolAndTrue case6SourceBlock3RowsPart5 (case6BoolAndTrue case6SourceBlock3RowsPart6 (case6BoolAndTrue case6SourceBlock3RowsPart7 (case6BoolAndTrue case6SourceBlock3RowsPart8 (case6BoolAndTrue case6SourceBlock3RowsPart9 (case6BoolAndTrue case6SourceBlock3RowsPart10 case6SourceBlock3RowsPart11)))))))))))

theorem case6SourceBlock3Keys :
    case6RangeCheck case6ActualBlockKeysOK 3 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  simp only [case6RowsForBlock3,List.all_append]
  exact (case6BoolAndTrue case6SourceBlock3KeysPart0 (case6BoolAndTrue case6SourceBlock3KeysPart1 (case6BoolAndTrue case6SourceBlock3KeysPart2 (case6BoolAndTrue case6SourceBlock3KeysPart3 (case6BoolAndTrue case6SourceBlock3KeysPart4 (case6BoolAndTrue case6SourceBlock3KeysPart5 (case6BoolAndTrue case6SourceBlock3KeysPart6 (case6BoolAndTrue case6SourceBlock3KeysPart7 (case6BoolAndTrue case6SourceBlock3KeysPart8 (case6BoolAndTrue case6SourceBlock3KeysPart9 (case6BoolAndTrue case6SourceBlock3KeysPart10 case6SourceBlock3KeysPart11)))))))))))

end Conjectures.Erdos.P931.FourThree
