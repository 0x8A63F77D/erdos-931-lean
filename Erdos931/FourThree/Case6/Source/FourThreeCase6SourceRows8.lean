module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock8Enum :
    case6RangeCheck case6RowBlockCheck 8 1 = true := by decide +kernel

theorem case6SourceBlock8RowsPart0Item0 : case6RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart0Item0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock8RowsPart0Item1 : case6RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart0Item1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock8RowsPart0Item2 : case6RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart0Item2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock8RowsPart0Item3 : case6RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart0Item3 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock8RowsPart0 : case6RowsForBlock8Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part0, List.all_cons, List.all_nil, case6SourceBlock8RowsPart0Item0, case6SourceBlock8RowsPart0Item1, case6SourceBlock8RowsPart0Item2, case6SourceBlock8RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart0 :
    case6RowsForBlock8Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart0Item0 (case6BoolAndTrue case6SourceBlock8KeysPart0Item1 (case6BoolAndTrue case6SourceBlock8KeysPart0Item2 (case6BoolAndTrue case6SourceBlock8KeysPart0Item3 rfl))))

theorem case6SourceBlock8RowsPart1Item0 : case6RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart1Item0 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock8RowsPart1Item1 : case6RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart1Item1 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock8RowsPart1Item2 : case6RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart1Item2 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock8RowsPart1Item3 : case6RowOk ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart1Item3 : decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock8RowsPart1 : case6RowsForBlock8Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part1, List.all_cons, List.all_nil, case6SourceBlock8RowsPart1Item0, case6SourceBlock8RowsPart1Item1, case6SourceBlock8RowsPart1Item2, case6SourceBlock8RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart1 :
    case6RowsForBlock8Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart1Item0 (case6BoolAndTrue case6SourceBlock8KeysPart1Item1 (case6BoolAndTrue case6SourceBlock8KeysPart1Item2 (case6BoolAndTrue case6SourceBlock8KeysPart1Item3 rfl))))

theorem case6SourceBlock8RowsPart2Item0 : case6RowOk ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart2Item0 : decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock8RowsPart2Item1 : case6RowOk ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart2Item1 : decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock8RowsPart2Item2 : case6RowOk ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart2Item2 : decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock8RowsPart2Item3 : case6RowOk ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart2Item3 : decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock8RowsPart2 : case6RowsForBlock8Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part2, List.all_cons, List.all_nil, case6SourceBlock8RowsPart2Item0, case6SourceBlock8RowsPart2Item1, case6SourceBlock8RowsPart2Item2, case6SourceBlock8RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart2 :
    case6RowsForBlock8Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart2Item0 (case6BoolAndTrue case6SourceBlock8KeysPart2Item1 (case6BoolAndTrue case6SourceBlock8KeysPart2Item2 (case6BoolAndTrue case6SourceBlock8KeysPart2Item3 rfl))))

theorem case6SourceBlock8RowsPart3Item0 : case6RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart3Item0 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock8RowsPart3Item1 : case6RowOk ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart3Item1 : decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock8RowsPart3Item2 : case6RowOk ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart3Item2 : decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock8RowsPart3Item3 : case6RowOk ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart3Item3 : decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock8RowsPart3 : case6RowsForBlock8Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part3, List.all_cons, List.all_nil, case6SourceBlock8RowsPart3Item0, case6SourceBlock8RowsPart3Item1, case6SourceBlock8RowsPart3Item2, case6SourceBlock8RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart3 :
    case6RowsForBlock8Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart3Item0 (case6BoolAndTrue case6SourceBlock8KeysPart3Item1 (case6BoolAndTrue case6SourceBlock8KeysPart3Item2 (case6BoolAndTrue case6SourceBlock8KeysPart3Item3 rfl))))

theorem case6SourceBlock8RowsPart4Item0 : case6RowOk ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart4Item0 : decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock8RowsPart4Item1 : case6RowOk ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart4Item1 : decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock8RowsPart4Item2 : case6RowOk ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart4Item2 : decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock8RowsPart4Item3 : case6RowOk ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart4Item3 : decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock8RowsPart4 : case6RowsForBlock8Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part4, List.all_cons, List.all_nil, case6SourceBlock8RowsPart4Item0, case6SourceBlock8RowsPart4Item1, case6SourceBlock8RowsPart4Item2, case6SourceBlock8RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart4 :
    case6RowsForBlock8Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart4Item0 (case6BoolAndTrue case6SourceBlock8KeysPart4Item1 (case6BoolAndTrue case6SourceBlock8KeysPart4Item2 (case6BoolAndTrue case6SourceBlock8KeysPart4Item3 rfl))))

theorem case6SourceBlock8RowsPart5Item0 : case6RowOk ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart5Item0 : decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock8RowsPart5Item1 : case6RowOk ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart5Item1 : decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock8RowsPart5Item2 : case6RowOk ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart5Item2 : decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock8RowsPart5Item3 : case6RowOk ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart5Item3 : decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock8RowsPart5 : case6RowsForBlock8Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part5, List.all_cons, List.all_nil, case6SourceBlock8RowsPart5Item0, case6SourceBlock8RowsPart5Item1, case6SourceBlock8RowsPart5Item2, case6SourceBlock8RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart5 :
    case6RowsForBlock8Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart5Item0 (case6BoolAndTrue case6SourceBlock8KeysPart5Item1 (case6BoolAndTrue case6SourceBlock8KeysPart5Item2 (case6BoolAndTrue case6SourceBlock8KeysPart5Item3 rfl))))

theorem case6SourceBlock8RowsPart6Item0 : case6RowOk ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart6Item0 : decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock8RowsPart6Item1 : case6RowOk ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart6Item1 : decide (((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock8RowsPart6Item2 : case6RowOk ((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart6Item2 : decide (((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock8RowsPart6Item3 : case6RowOk ((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart6Item3 : decide (((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock8RowsPart6 : case6RowsForBlock8Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part6, List.all_cons, List.all_nil, case6SourceBlock8RowsPart6Item0, case6SourceBlock8RowsPart6Item1, case6SourceBlock8RowsPart6Item2, case6SourceBlock8RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart6 :
    case6RowsForBlock8Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart6Item0 (case6BoolAndTrue case6SourceBlock8KeysPart6Item1 (case6BoolAndTrue case6SourceBlock8KeysPart6Item2 (case6BoolAndTrue case6SourceBlock8KeysPart6Item3 rfl))))

theorem case6SourceBlock8RowsPart7Item0 : case6RowOk ((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart7Item0 : decide (((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock8RowsPart7Item1 : case6RowOk ((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart7Item1 : decide (((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock8RowsPart7Item2 : case6RowOk ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (by decide +kernel)
theorem case6SourceBlock8KeysPart7Item2 : decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock8RowsPart7 : case6RowsForBlock8Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part7, List.all_cons, List.all_nil, case6SourceBlock8RowsPart7Item0, case6SourceBlock8RowsPart7Item1, case6SourceBlock8RowsPart7Item2, Bool.true_and]

theorem case6SourceBlock8KeysPart7 :
    case6RowsForBlock8Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart7Item0 (case6BoolAndTrue case6SourceBlock8KeysPart7Item1 (case6BoolAndTrue case6SourceBlock8KeysPart7Item2 rfl)))

theorem case6SourceBlock8Rows :
    case6RangeCheck case6ActualBlockRowsOK 8 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock8.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock8RowsPart0 p hp

theorem case6SourceBlock8Keys :
    case6RangeCheck case6ActualBlockKeysOK 8 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock8KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
