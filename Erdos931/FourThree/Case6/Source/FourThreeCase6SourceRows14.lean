module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock14Enum :
    case6RangeCheck case6RowBlockCheck 14 1 = true := by decide +kernel

theorem case6SourceBlock14RowsPart0Item0 : case6RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart0Item0 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock14RowsPart0Item1 : case6RowOk ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart0Item1 : decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock14RowsPart0Item2 : case6RowOk ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart0Item2 : decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock14RowsPart0Item3 : case6RowOk ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart0Item3 : decide (((14,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock14RowsPart0 : case6RowsForBlock14Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part0, List.all_cons, List.all_nil, case6SourceBlock14RowsPart0Item0, case6SourceBlock14RowsPart0Item1, case6SourceBlock14RowsPart0Item2, case6SourceBlock14RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart0 :
    case6RowsForBlock14Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart0Item0 (case6BoolAndTrue case6SourceBlock14KeysPart0Item1 (case6BoolAndTrue case6SourceBlock14KeysPart0Item2 (case6BoolAndTrue case6SourceBlock14KeysPart0Item3 rfl))))

theorem case6SourceBlock14RowsPart1Item0 : case6RowOk ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart1Item0 : decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock14RowsPart1Item1 : case6RowOk ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart1Item1 : decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock14RowsPart1Item2 : case6RowOk ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart1Item2 : decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock14RowsPart1Item3 : case6RowOk ((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart1Item3 : decide (((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock14RowsPart1 : case6RowsForBlock14Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part1, List.all_cons, List.all_nil, case6SourceBlock14RowsPart1Item0, case6SourceBlock14RowsPart1Item1, case6SourceBlock14RowsPart1Item2, case6SourceBlock14RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart1 :
    case6RowsForBlock14Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart1Item0 (case6BoolAndTrue case6SourceBlock14KeysPart1Item1 (case6BoolAndTrue case6SourceBlock14KeysPart1Item2 (case6BoolAndTrue case6SourceBlock14KeysPart1Item3 rfl))))

theorem case6SourceBlock14RowsPart2Item0 : case6RowOk ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart2Item0 : decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock14RowsPart2Item1 : case6RowOk ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart2Item1 : decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock14RowsPart2Item2 : case6RowOk ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart2Item2 : decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock14RowsPart2Item3 : case6RowOk ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart2Item3 : decide (((14,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock14RowsPart2 : case6RowsForBlock14Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part2, List.all_cons, List.all_nil, case6SourceBlock14RowsPart2Item0, case6SourceBlock14RowsPart2Item1, case6SourceBlock14RowsPart2Item2, case6SourceBlock14RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart2 :
    case6RowsForBlock14Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart2Item0 (case6BoolAndTrue case6SourceBlock14KeysPart2Item1 (case6BoolAndTrue case6SourceBlock14KeysPart2Item2 (case6BoolAndTrue case6SourceBlock14KeysPart2Item3 rfl))))

theorem case6SourceBlock14RowsPart3Item0 : case6RowOk ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart3Item0 : decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock14RowsPart3Item1 : case6RowOk ((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart3Item1 : decide (((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock14RowsPart3Item2 : case6RowOk ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart3Item2 : decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock14RowsPart3Item3 : case6RowOk ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart3Item3 : decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock14RowsPart3 : case6RowsForBlock14Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part3, List.all_cons, List.all_nil, case6SourceBlock14RowsPart3Item0, case6SourceBlock14RowsPart3Item1, case6SourceBlock14RowsPart3Item2, case6SourceBlock14RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart3 :
    case6RowsForBlock14Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart3Item0 (case6BoolAndTrue case6SourceBlock14KeysPart3Item1 (case6BoolAndTrue case6SourceBlock14KeysPart3Item2 (case6BoolAndTrue case6SourceBlock14KeysPart3Item3 rfl))))

theorem case6SourceBlock14RowsPart4Item0 : case6RowOk ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart4Item0 : decide (((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock14RowsPart4Item1 : case6RowOk ((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart4Item1 : decide (((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock14RowsPart4Item2 : case6RowOk ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart4Item2 : decide (((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock14RowsPart4Item3 : case6RowOk ((14,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart4Item3 : decide (((14,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock14RowsPart4 : case6RowsForBlock14Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part4, List.all_cons, List.all_nil, case6SourceBlock14RowsPart4Item0, case6SourceBlock14RowsPart4Item1, case6SourceBlock14RowsPart4Item2, case6SourceBlock14RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart4 :
    case6RowsForBlock14Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart4Item0 (case6BoolAndTrue case6SourceBlock14KeysPart4Item1 (case6BoolAndTrue case6SourceBlock14KeysPart4Item2 (case6BoolAndTrue case6SourceBlock14KeysPart4Item3 rfl))))

theorem case6SourceBlock14RowsPart5Item0 : case6RowOk ((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart5Item0 : decide (((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock14RowsPart5Item1 : case6RowOk ((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart5Item1 : decide (((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock14RowsPart5Item2 : case6RowOk ((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart5Item2 : decide (((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock14RowsPart5Item3 : case6RowOk ((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart5Item3 : decide (((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock14RowsPart5 : case6RowsForBlock14Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part5, List.all_cons, List.all_nil, case6SourceBlock14RowsPart5Item0, case6SourceBlock14RowsPart5Item1, case6SourceBlock14RowsPart5Item2, case6SourceBlock14RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart5 :
    case6RowsForBlock14Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart5Item0 (case6BoolAndTrue case6SourceBlock14KeysPart5Item1 (case6BoolAndTrue case6SourceBlock14KeysPart5Item2 (case6BoolAndTrue case6SourceBlock14KeysPart5Item3 rfl))))

theorem case6SourceBlock14RowsPart6Item0 : case6RowOk ((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart6Item0 : decide (((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock14RowsPart6Item1 : case6RowOk ((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart6Item1 : decide (((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock14RowsPart6Item2 : case6RowOk ((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart6Item2 : decide (((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock14RowsPart6Item3 : case6RowOk ((14,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart6Item3 : decide (((14,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93 (by decide))

theorem case6SourceBlock14RowsPart6 : case6RowsForBlock14Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part6, List.all_cons, List.all_nil, case6SourceBlock14RowsPart6Item0, case6SourceBlock14RowsPart6Item1, case6SourceBlock14RowsPart6Item2, case6SourceBlock14RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart6 :
    case6RowsForBlock14Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart6Item0 (case6BoolAndTrue case6SourceBlock14KeysPart6Item1 (case6BoolAndTrue case6SourceBlock14KeysPart6Item2 (case6BoolAndTrue case6SourceBlock14KeysPart6Item3 rfl))))

theorem case6SourceBlock14RowsPart7Item0 : case6RowOk ((14,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart7Item0 : decide (((14,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock14RowsPart7Item1 : case6RowOk ((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart7Item1 : decide (((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock14RowsPart7Item2 : case6RowOk ((14,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110
    (by decide) (by decide +kernel)
theorem case6SourceBlock14KeysPart7Item2 : decide (((14,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110 (by decide))

theorem case6SourceBlock14RowsPart7 : case6RowsForBlock14Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part7, List.all_cons, List.all_nil, case6SourceBlock14RowsPart7Item0, case6SourceBlock14RowsPart7Item1, case6SourceBlock14RowsPart7Item2, Bool.true_and]

theorem case6SourceBlock14KeysPart7 :
    case6RowsForBlock14Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart7Item0 (case6BoolAndTrue case6SourceBlock14KeysPart7Item1 (case6BoolAndTrue case6SourceBlock14KeysPart7Item2 rfl)))

theorem case6SourceBlock14Rows :
    case6RangeCheck case6ActualBlockRowsOK 14 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock14.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock14RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock14RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock14RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock14RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock14RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock14RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock14RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock14RowsPart0 p hp

theorem case6SourceBlock14Keys :
    case6RangeCheck case6ActualBlockKeysOK 14 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock14KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock14KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock14KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock14KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock14KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock14KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock14KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock14KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
