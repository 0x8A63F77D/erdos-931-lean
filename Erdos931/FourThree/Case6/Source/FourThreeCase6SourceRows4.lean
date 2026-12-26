module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock4Enum :
    case6RangeCheck case6RowBlockCheck 4 1 = true := by decide +kernel

theorem case6SourceBlock4RowsPart0Item0 : case6RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart0Item0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock4RowsPart0Item1 : case6RowOk ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart0Item1 : decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock4RowsPart0Item2 : case6RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart0Item2 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock4RowsPart0Item3 : case6RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart0Item3 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock4RowsPart0 : case6RowsForBlock4Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part0, List.all_cons, List.all_nil, case6SourceBlock4RowsPart0Item0, case6SourceBlock4RowsPart0Item1, case6SourceBlock4RowsPart0Item2, case6SourceBlock4RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart0 :
    case6RowsForBlock4Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart0Item0 (case6BoolAndTrue case6SourceBlock4KeysPart0Item1 (case6BoolAndTrue case6SourceBlock4KeysPart0Item2 (case6BoolAndTrue case6SourceBlock4KeysPart0Item3 rfl))))

theorem case6SourceBlock4RowsPart1Item0 : case6RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart1Item0 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock4RowsPart1Item1 : case6RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart1Item1 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock4RowsPart1Item2 : case6RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart1Item2 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock4RowsPart1Item3 : case6RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart1Item3 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock4RowsPart1 : case6RowsForBlock4Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part1, List.all_cons, List.all_nil, case6SourceBlock4RowsPart1Item0, case6SourceBlock4RowsPart1Item1, case6SourceBlock4RowsPart1Item2, case6SourceBlock4RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart1 :
    case6RowsForBlock4Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart1Item0 (case6BoolAndTrue case6SourceBlock4KeysPart1Item1 (case6BoolAndTrue case6SourceBlock4KeysPart1Item2 (case6BoolAndTrue case6SourceBlock4KeysPart1Item3 rfl))))

theorem case6SourceBlock4RowsPart2Item0 : case6RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart2Item0 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock4RowsPart2Item1 : case6RowOk ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart2Item1 : decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock4RowsPart2Item2 : case6RowOk ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart2Item2 : decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85 (by decide))

theorem case6SourceBlock4RowsPart2Item3 : case6RowOk ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry98 case6BEntryMem98
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart2Item3 : decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry98 case6BEntryMem98 (by decide))

theorem case6SourceBlock4RowsPart2 : case6RowsForBlock4Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part2, List.all_cons, List.all_nil, case6SourceBlock4RowsPart2Item0, case6SourceBlock4RowsPart2Item1, case6SourceBlock4RowsPart2Item2, case6SourceBlock4RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart2 :
    case6RowsForBlock4Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart2Item0 (case6BoolAndTrue case6SourceBlock4KeysPart2Item1 (case6BoolAndTrue case6SourceBlock4KeysPart2Item2 (case6BoolAndTrue case6SourceBlock4KeysPart2Item3 rfl))))

theorem case6SourceBlock4RowsPart3Item0 : case6RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart3Item0 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock4RowsPart3Item1 : case6RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart3Item1 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock4RowsPart3Item2 : case6RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart3Item2 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock4RowsPart3Item3 : case6RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart3Item3 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock4RowsPart3 : case6RowsForBlock4Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part3, List.all_cons, List.all_nil, case6SourceBlock4RowsPart3Item0, case6SourceBlock4RowsPart3Item1, case6SourceBlock4RowsPart3Item2, case6SourceBlock4RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart3 :
    case6RowsForBlock4Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart3Item0 (case6BoolAndTrue case6SourceBlock4KeysPart3Item1 (case6BoolAndTrue case6SourceBlock4KeysPart3Item2 (case6BoolAndTrue case6SourceBlock4KeysPart3Item3 rfl))))

theorem case6SourceBlock4RowsPart4Item0 : case6RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart4Item0 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock4RowsPart4Item1 : case6RowOk ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart4Item1 : decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock4RowsPart4Item2 : case6RowOk ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart4Item2 : decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86 (by decide))

theorem case6SourceBlock4RowsPart4Item3 : case6RowOk ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry99 case6BEntryMem99
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart4Item3 : decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry99 case6BEntryMem99 (by decide))

theorem case6SourceBlock4RowsPart4 : case6RowsForBlock4Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part4, List.all_cons, List.all_nil, case6SourceBlock4RowsPart4Item0, case6SourceBlock4RowsPart4Item1, case6SourceBlock4RowsPart4Item2, case6SourceBlock4RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart4 :
    case6RowsForBlock4Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart4Item0 (case6BoolAndTrue case6SourceBlock4KeysPart4Item1 (case6BoolAndTrue case6SourceBlock4KeysPart4Item2 (case6BoolAndTrue case6SourceBlock4KeysPart4Item3 rfl))))

theorem case6SourceBlock4RowsPart5Item0 : case6RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart5Item0 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock4RowsPart5Item1 : case6RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart5Item1 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock4RowsPart5Item2 : case6RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart5Item2 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock4RowsPart5Item3 : case6RowOk ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart5Item3 : decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock4RowsPart5 : case6RowsForBlock4Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part5, List.all_cons, List.all_nil, case6SourceBlock4RowsPart5Item0, case6SourceBlock4RowsPart5Item1, case6SourceBlock4RowsPart5Item2, case6SourceBlock4RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart5 :
    case6RowsForBlock4Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart5Item0 (case6BoolAndTrue case6SourceBlock4KeysPart5Item1 (case6BoolAndTrue case6SourceBlock4KeysPart5Item2 (case6BoolAndTrue case6SourceBlock4KeysPart5Item3 rfl))))

theorem case6SourceBlock4RowsPart6Item0 : case6RowOk ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart6Item0 : decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87 (by decide))

theorem case6SourceBlock4RowsPart6Item1 : case6RowOk ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry100 case6BEntryMem100
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart6Item1 : decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry100 case6BEntryMem100 (by decide))

theorem case6SourceBlock4RowsPart6Item2 : case6RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart6Item2 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock4RowsPart6Item3 : case6RowOk ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart6Item3 : decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock4RowsPart6 : case6RowsForBlock4Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part6, List.all_cons, List.all_nil, case6SourceBlock4RowsPart6Item0, case6SourceBlock4RowsPart6Item1, case6SourceBlock4RowsPart6Item2, case6SourceBlock4RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart6 :
    case6RowsForBlock4Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart6Item0 (case6BoolAndTrue case6SourceBlock4KeysPart6Item1 (case6BoolAndTrue case6SourceBlock4KeysPart6Item2 (case6BoolAndTrue case6SourceBlock4KeysPart6Item3 rfl))))

theorem case6SourceBlock4RowsPart7Item0 : case6RowOk ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart7Item0 : decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88 (by decide))

theorem case6SourceBlock4RowsPart7Item1 : case6RowOk ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry101 case6BEntryMem101
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart7Item1 : decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry101 case6BEntryMem101 (by decide))

theorem case6SourceBlock4RowsPart7Item2 : case6RowOk ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart7Item2 : decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89 (by decide))

theorem case6SourceBlock4RowsPart7Item3 : case6RowOk ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry102 case6BEntryMem102
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart7Item3 : decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry102 case6BEntryMem102 (by decide))

theorem case6SourceBlock4RowsPart7 : case6RowsForBlock4Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part7, List.all_cons, List.all_nil, case6SourceBlock4RowsPart7Item0, case6SourceBlock4RowsPart7Item1, case6SourceBlock4RowsPart7Item2, case6SourceBlock4RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart7 :
    case6RowsForBlock4Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart7Item0 (case6BoolAndTrue case6SourceBlock4KeysPart7Item1 (case6BoolAndTrue case6SourceBlock4KeysPart7Item2 (case6BoolAndTrue case6SourceBlock4KeysPart7Item3 rfl))))

theorem case6SourceBlock4RowsPart8Item0 : case6RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart8Item0 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock4RowsPart8Item1 : case6RowOk ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart8Item1 : decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock4RowsPart8Item2 : case6RowOk ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart8Item2 : decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock4RowsPart8Item3 : case6RowOk ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart8Item3 : decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock4RowsPart8 : case6RowsForBlock4Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part8, List.all_cons, List.all_nil, case6SourceBlock4RowsPart8Item0, case6SourceBlock4RowsPart8Item1, case6SourceBlock4RowsPart8Item2, case6SourceBlock4RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart8 :
    case6RowsForBlock4Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart8Item0 (case6BoolAndTrue case6SourceBlock4KeysPart8Item1 (case6BoolAndTrue case6SourceBlock4KeysPart8Item2 (case6BoolAndTrue case6SourceBlock4KeysPart8Item3 rfl))))

theorem case6SourceBlock4RowsPart9Item0 : case6RowOk ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart9Item0 : decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock4RowsPart9Item1 : case6RowOk ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart9Item1 : decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103 (by decide))

theorem case6SourceBlock4RowsPart9Item2 : case6RowOk ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry104 case6BEntryMem104
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart9Item2 : decide (((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry104 case6BEntryMem104 (by decide))

theorem case6SourceBlock4RowsPart9Item3 : case6RowOk ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart9Item3 : decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock4RowsPart9 : case6RowsForBlock4Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part9, List.all_cons, List.all_nil, case6SourceBlock4RowsPart9Item0, case6SourceBlock4RowsPart9Item1, case6SourceBlock4RowsPart9Item2, case6SourceBlock4RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart9 :
    case6RowsForBlock4Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart9Item0 (case6BoolAndTrue case6SourceBlock4KeysPart9Item1 (case6BoolAndTrue case6SourceBlock4KeysPart9Item2 (case6BoolAndTrue case6SourceBlock4KeysPart9Item3 rfl))))

theorem case6SourceBlock4RowsPart10Item0 : case6RowOk ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart10Item0 : decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock4RowsPart10Item1 : case6RowOk ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart10Item1 : decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93 (by decide))

theorem case6SourceBlock4RowsPart10Item2 : case6RowOk ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart10Item2 : decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105 (by decide))

theorem case6SourceBlock4RowsPart10Item3 : case6RowOk ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry106 case6BEntryMem106
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart10Item3 : decide (((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry106 case6BEntryMem106 (by decide))

theorem case6SourceBlock4RowsPart10 : case6RowsForBlock4Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part10, List.all_cons, List.all_nil, case6SourceBlock4RowsPart10Item0, case6SourceBlock4RowsPart10Item1, case6SourceBlock4RowsPart10Item2, case6SourceBlock4RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart10 :
    case6RowsForBlock4Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart10Item0 (case6BoolAndTrue case6SourceBlock4KeysPart10Item1 (case6BoolAndTrue case6SourceBlock4KeysPart10Item2 (case6BoolAndTrue case6SourceBlock4KeysPart10Item3 rfl))))

theorem case6SourceBlock4RowsPart11Item0 : case6RowOk ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart11Item0 : decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock4RowsPart11Item1 : case6RowOk ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart11Item1 : decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107 (by decide))

theorem case6SourceBlock4RowsPart11Item2 : case6RowOk ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry108 case6BEntryMem108
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart11Item2 : decide (((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry108 case6BEntryMem108 (by decide))

theorem case6SourceBlock4RowsPart11Item3 : case6RowOk ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry109 case6BEntryMem109
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart11Item3 : decide (((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry109 case6BEntryMem109 (by decide))

theorem case6SourceBlock4RowsPart11 : case6RowsForBlock4Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part11, List.all_cons, List.all_nil, case6SourceBlock4RowsPart11Item0, case6SourceBlock4RowsPart11Item1, case6SourceBlock4RowsPart11Item2, case6SourceBlock4RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart11 :
    case6RowsForBlock4Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart11Item0 (case6BoolAndTrue case6SourceBlock4KeysPart11Item1 (case6BoolAndTrue case6SourceBlock4KeysPart11Item2 (case6BoolAndTrue case6SourceBlock4KeysPart11Item3 rfl))))

theorem case6SourceBlock4RowsPart12Item0 : case6RowOk ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart12Item0 : decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock4RowsPart12Item1 : case6RowOk ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart12Item1 : decide (((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110 (by decide))

theorem case6SourceBlock4RowsPart12Item2 : case6RowOk ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart12Item2 : decide (((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111 (by decide))

theorem case6SourceBlock4RowsPart12Item3 : case6RowOk ((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry112 case6BEntryMem112
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart12Item3 : decide (((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry112 case6BEntryMem112 (by decide))

theorem case6SourceBlock4RowsPart12 : case6RowsForBlock4Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part12, List.all_cons, List.all_nil, case6SourceBlock4RowsPart12Item0, case6SourceBlock4RowsPart12Item1, case6SourceBlock4RowsPart12Item2, case6SourceBlock4RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart12 :
    case6RowsForBlock4Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart12Item0 (case6BoolAndTrue case6SourceBlock4KeysPart12Item1 (case6BoolAndTrue case6SourceBlock4KeysPart12Item2 (case6BoolAndTrue case6SourceBlock4KeysPart12Item3 rfl))))

theorem case6SourceBlock4RowsPart13Item0 : case6RowOk ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart13Item0 : decide (((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113 (by decide))

theorem case6SourceBlock4RowsPart13Item1 : case6RowOk ((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry114 case6BEntryMem114
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart13Item1 : decide (((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry114 case6BEntryMem114 (by decide))

theorem case6SourceBlock4RowsPart13Item2 : case6RowOk ((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry115 case6BEntryMem115
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart13Item2 : decide (((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry115 case6BEntryMem115 (by decide))

theorem case6SourceBlock4RowsPart13Item3 : case6RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart13Item3 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock4RowsPart13 : case6RowsForBlock4Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part13, List.all_cons, List.all_nil, case6SourceBlock4RowsPart13Item0, case6SourceBlock4RowsPart13Item1, case6SourceBlock4RowsPart13Item2, case6SourceBlock4RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart13 :
    case6RowsForBlock4Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart13Item0 (case6BoolAndTrue case6SourceBlock4KeysPart13Item1 (case6BoolAndTrue case6SourceBlock4KeysPart13Item2 (case6BoolAndTrue case6SourceBlock4KeysPart13Item3 rfl))))

theorem case6SourceBlock4RowsPart14Item0 : case6RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart14Item0 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84 (by decide))

theorem case6SourceBlock4RowsPart14Item1 : case6RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart14Item1 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96 (by decide))

theorem case6SourceBlock4RowsPart14Item2 : case6RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry116 case6BEntryMem116
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart14Item2 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry116 case6BEntryMem116 (by decide))

theorem case6SourceBlock4RowsPart14Item3 : case6RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart14Item3 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97 (by decide))

theorem case6SourceBlock4RowsPart14 : case6RowsForBlock4Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part14, List.all_cons, List.all_nil, case6SourceBlock4RowsPart14Item0, case6SourceBlock4RowsPart14Item1, case6SourceBlock4RowsPart14Item2, case6SourceBlock4RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart14 :
    case6RowsForBlock4Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart14Item0 (case6BoolAndTrue case6SourceBlock4KeysPart14Item1 (case6BoolAndTrue case6SourceBlock4KeysPart14Item2 (case6BoolAndTrue case6SourceBlock4KeysPart14Item3 rfl))))

theorem case6SourceBlock4RowsPart15Item0 : case6RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry117 case6BEntryMem117
    (by decide) (by decide +kernel)
theorem case6SourceBlock4KeysPart15Item0 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry117 case6BEntryMem117 (by decide))

theorem case6SourceBlock4RowsPart15 : case6RowsForBlock4Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part15, List.all_cons, List.all_nil, case6SourceBlock4RowsPart15Item0, Bool.true_and]

theorem case6SourceBlock4KeysPart15 :
    case6RowsForBlock4Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart15Item0 rfl)

theorem case6SourceBlock4Rows :
    case6RangeCheck case6ActualBlockRowsOK 4 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock4.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock4RowsPart0 p hp

theorem case6SourceBlock4Keys :
    case6RangeCheck case6ActualBlockKeysOK 4 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock4KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
