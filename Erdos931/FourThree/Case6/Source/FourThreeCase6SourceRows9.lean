module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock9Enum :
    case6RangeCheck case6RowBlockCheck 9 1 = true := by decide +kernel

theorem case6SourceBlock9RowsPart0Item0 : case6RowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart0Item0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock9RowsPart0Item1 : case6RowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart0Item1 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock9RowsPart0Item2 : case6RowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart0Item2 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock9RowsPart0Item3 : case6RowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart0Item3 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock9RowsPart0 : case6RowsForBlock9Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part0, List.all_cons, List.all_nil, case6SourceBlock9RowsPart0Item0, case6SourceBlock9RowsPart0Item1, case6SourceBlock9RowsPart0Item2, case6SourceBlock9RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart0 :
    case6RowsForBlock9Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart0Item0 (case6BoolAndTrue case6SourceBlock9KeysPart0Item1 (case6BoolAndTrue case6SourceBlock9KeysPart0Item2 (case6BoolAndTrue case6SourceBlock9KeysPart0Item3 rfl))))

theorem case6SourceBlock9RowsPart1Item0 : case6RowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart1Item0 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock9RowsPart1Item1 : case6RowOk ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart1Item1 : decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock9RowsPart1Item2 : case6RowOk ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart1Item2 : decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock9RowsPart1Item3 : case6RowOk ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart1Item3 : decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock9RowsPart1 : case6RowsForBlock9Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part1, List.all_cons, List.all_nil, case6SourceBlock9RowsPart1Item0, case6SourceBlock9RowsPart1Item1, case6SourceBlock9RowsPart1Item2, case6SourceBlock9RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart1 :
    case6RowsForBlock9Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart1Item0 (case6BoolAndTrue case6SourceBlock9KeysPart1Item1 (case6BoolAndTrue case6SourceBlock9KeysPart1Item2 (case6BoolAndTrue case6SourceBlock9KeysPart1Item3 rfl))))

theorem case6SourceBlock9RowsPart2Item0 : case6RowOk ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart2Item0 : decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock9RowsPart2Item1 : case6RowOk ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart2Item1 : decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85 (by decide))

theorem case6SourceBlock9RowsPart2Item2 : case6RowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart2Item2 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock9RowsPart2Item3 : case6RowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart2Item3 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock9RowsPart2 : case6RowsForBlock9Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part2, List.all_cons, List.all_nil, case6SourceBlock9RowsPart2Item0, case6SourceBlock9RowsPart2Item1, case6SourceBlock9RowsPart2Item2, case6SourceBlock9RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart2 :
    case6RowsForBlock9Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart2Item0 (case6BoolAndTrue case6SourceBlock9KeysPart2Item1 (case6BoolAndTrue case6SourceBlock9KeysPart2Item2 (case6BoolAndTrue case6SourceBlock9KeysPart2Item3 rfl))))

theorem case6SourceBlock9RowsPart3Item0 : case6RowOk ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart3Item0 : decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock9RowsPart3Item1 : case6RowOk ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart3Item1 : decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock9RowsPart3Item2 : case6RowOk ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart3Item2 : decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock9RowsPart3Item3 : case6RowOk ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart3Item3 : decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock9RowsPart3 : case6RowsForBlock9Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part3, List.all_cons, List.all_nil, case6SourceBlock9RowsPart3Item0, case6SourceBlock9RowsPart3Item1, case6SourceBlock9RowsPart3Item2, case6SourceBlock9RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart3 :
    case6RowsForBlock9Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart3Item0 (case6BoolAndTrue case6SourceBlock9KeysPart3Item1 (case6BoolAndTrue case6SourceBlock9KeysPart3Item2 (case6BoolAndTrue case6SourceBlock9KeysPart3Item3 rfl))))

theorem case6SourceBlock9RowsPart4Item0 : case6RowOk ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart4Item0 : decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86 (by decide))

theorem case6SourceBlock9RowsPart4Item1 : case6RowOk ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart4Item1 : decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock9RowsPart4Item2 : case6RowOk ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart4Item2 : decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock9RowsPart4Item3 : case6RowOk ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart4Item3 : decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock9RowsPart4 : case6RowsForBlock9Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part4, List.all_cons, List.all_nil, case6SourceBlock9RowsPart4Item0, case6SourceBlock9RowsPart4Item1, case6SourceBlock9RowsPart4Item2, case6SourceBlock9RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart4 :
    case6RowsForBlock9Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart4Item0 (case6BoolAndTrue case6SourceBlock9KeysPart4Item1 (case6BoolAndTrue case6SourceBlock9KeysPart4Item2 (case6BoolAndTrue case6SourceBlock9KeysPart4Item3 rfl))))

theorem case6SourceBlock9RowsPart5Item0 : case6RowOk ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart5Item0 : decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock9RowsPart5Item1 : case6RowOk ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart5Item1 : decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87 (by decide))

theorem case6SourceBlock9RowsPart5Item2 : case6RowOk ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart5Item2 : decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock9RowsPart5Item3 : case6RowOk ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart5Item3 : decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock9RowsPart5 : case6RowsForBlock9Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part5, List.all_cons, List.all_nil, case6SourceBlock9RowsPart5Item0, case6SourceBlock9RowsPart5Item1, case6SourceBlock9RowsPart5Item2, case6SourceBlock9RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart5 :
    case6RowsForBlock9Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart5Item0 (case6BoolAndTrue case6SourceBlock9KeysPart5Item1 (case6BoolAndTrue case6SourceBlock9KeysPart5Item2 (case6BoolAndTrue case6SourceBlock9KeysPart5Item3 rfl))))

theorem case6SourceBlock9RowsPart6Item0 : case6RowOk ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart6Item0 : decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88 (by decide))

theorem case6SourceBlock9RowsPart6Item1 : case6RowOk ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart6Item1 : decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89 (by decide))

theorem case6SourceBlock9RowsPart6Item2 : case6RowOk ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart6Item2 : decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock9RowsPart6Item3 : case6RowOk ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart6Item3 : decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock9RowsPart6 : case6RowsForBlock9Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part6, List.all_cons, List.all_nil, case6SourceBlock9RowsPart6Item0, case6SourceBlock9RowsPart6Item1, case6SourceBlock9RowsPart6Item2, case6SourceBlock9RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart6 :
    case6RowsForBlock9Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart6Item0 (case6BoolAndTrue case6SourceBlock9KeysPart6Item1 (case6BoolAndTrue case6SourceBlock9KeysPart6Item2 (case6BoolAndTrue case6SourceBlock9KeysPart6Item3 rfl))))

theorem case6SourceBlock9RowsPart7Item0 : case6RowOk ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart7Item0 : decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock9RowsPart7Item1 : case6RowOk ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart7Item1 : decide (((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock9RowsPart7Item2 : case6RowOk ((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart7Item2 : decide (((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock9RowsPart7Item3 : case6RowOk ((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart7Item3 : decide (((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103 (by decide))

theorem case6SourceBlock9RowsPart7 : case6RowsForBlock9Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part7, List.all_cons, List.all_nil, case6SourceBlock9RowsPart7Item0, case6SourceBlock9RowsPart7Item1, case6SourceBlock9RowsPart7Item2, case6SourceBlock9RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart7 :
    case6RowsForBlock9Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart7Item0 (case6BoolAndTrue case6SourceBlock9KeysPart7Item1 (case6BoolAndTrue case6SourceBlock9KeysPart7Item2 (case6BoolAndTrue case6SourceBlock9KeysPart7Item3 rfl))))

theorem case6SourceBlock9RowsPart8Item0 : case6RowOk ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart8Item0 : decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock9RowsPart8Item1 : case6RowOk ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart8Item1 : decide (((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock9RowsPart8Item2 : case6RowOk ((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart8Item2 : decide (((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93 (by decide))

theorem case6SourceBlock9RowsPart8Item3 : case6RowOk ((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart8Item3 : decide (((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105 (by decide))

theorem case6SourceBlock9RowsPart8 : case6RowsForBlock9Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part8, List.all_cons, List.all_nil, case6SourceBlock9RowsPart8Item0, case6SourceBlock9RowsPart8Item1, case6SourceBlock9RowsPart8Item2, case6SourceBlock9RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart8 :
    case6RowsForBlock9Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart8Item0 (case6BoolAndTrue case6SourceBlock9KeysPart8Item1 (case6BoolAndTrue case6SourceBlock9KeysPart8Item2 (case6BoolAndTrue case6SourceBlock9KeysPart8Item3 rfl))))

theorem case6SourceBlock9RowsPart9Item0 : case6RowOk ((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart9Item0 : decide (((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock9RowsPart9Item1 : case6RowOk ((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart9Item1 : decide (((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107 (by decide))

theorem case6SourceBlock9RowsPart9Item2 : case6RowOk ((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart9Item2 : decide (((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock9RowsPart9Item3 : case6RowOk ((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart9Item3 : decide (((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110 (by decide))

theorem case6SourceBlock9RowsPart9 : case6RowsForBlock9Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part9, List.all_cons, List.all_nil, case6SourceBlock9RowsPart9Item0, case6SourceBlock9RowsPart9Item1, case6SourceBlock9RowsPart9Item2, case6SourceBlock9RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart9 :
    case6RowsForBlock9Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart9Item0 (case6BoolAndTrue case6SourceBlock9KeysPart9Item1 (case6BoolAndTrue case6SourceBlock9KeysPart9Item2 (case6BoolAndTrue case6SourceBlock9KeysPart9Item3 rfl))))

theorem case6SourceBlock9RowsPart10Item0 : case6RowOk ((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart10Item0 : decide (((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111 (by decide))

theorem case6SourceBlock9RowsPart10Item1 : case6RowOk ((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart10Item1 : decide (((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113 (by decide))

theorem case6SourceBlock9RowsPart10Item2 : case6RowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart10Item2 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock9RowsPart10Item3 : case6RowOk ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84
    (by decide) (by decide +kernel)
theorem case6SourceBlock9KeysPart10Item3 : decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84 (by decide))

theorem case6SourceBlock9RowsPart10 : case6RowsForBlock9Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part10, List.all_cons, List.all_nil, case6SourceBlock9RowsPart10Item0, case6SourceBlock9RowsPart10Item1, case6SourceBlock9RowsPart10Item2, case6SourceBlock9RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart10 :
    case6RowsForBlock9Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart10Item0 (case6BoolAndTrue case6SourceBlock9KeysPart10Item1 (case6BoolAndTrue case6SourceBlock9KeysPart10Item2 (case6BoolAndTrue case6SourceBlock9KeysPart10Item3 rfl))))

theorem case6SourceBlock9Rows :
    case6RangeCheck case6ActualBlockRowsOK 9 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock9.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock9RowsPart0 p hp

theorem case6SourceBlock9Keys :
    case6RangeCheck case6ActualBlockKeysOK 9 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock9KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
