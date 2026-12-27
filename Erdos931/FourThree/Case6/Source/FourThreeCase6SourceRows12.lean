module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock12Enum :
    case6RangeCheck case6RowBlockCheck 12 1 = true :=
  case6BoundedRows_check 12 (by decide +kernel)

private theorem case6SourceBlock12RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry11.2)) && ((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry60.2)))) = true := by decide +kernel

theorem case6SourceBlock12RowsPart0Item0 : case6RowOk ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock12KeysPart0Item0 : decide (((12,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock12RowsPart0Item1 : case6RowOk ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock12KeysPart0Item1 : decide (((12,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock12RowsPart0Item2 : case6RowOk ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock12KeysPart0Item2 : decide (((12,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock12RowsPart0Item3 : case6RowOk ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock12KeysPart0Item3 : decide (((12,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock12RowsPart0 : case6RowsForBlock12Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock12Part0, List.all_cons, List.all_nil, case6SourceBlock12RowsPart0Item0, case6SourceBlock12RowsPart0Item1, case6SourceBlock12RowsPart0Item2, case6SourceBlock12RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock12KeysPart0 :
    case6RowsForBlock12Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock12KeysPart0Item0 (case6BoolAndTrue case6SourceBlock12KeysPart0Item1 (case6BoolAndTrue case6SourceBlock12KeysPart0Item2 (case6BoolAndTrue case6SourceBlock12KeysPart0Item3 rfl))))

theorem case6SourceBlock12RowsPart1Item0 : case6RowOk ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock12KeysPart1Item0 : decide (((12,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock12RowsPart1Item1 : case6RowOk ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock12KeysPart1Item1 : decide (((12,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock12RowsPart1Item2 : case6RowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock12KeysPart1Item2 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock12RowsPart1Item3 : case6RowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock12KeysPart1Item3 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock12RowsPart1 : case6RowsForBlock12Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock12Part1, List.all_cons, List.all_nil, case6SourceBlock12RowsPart1Item0, case6SourceBlock12RowsPart1Item1, case6SourceBlock12RowsPart1Item2, case6SourceBlock12RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock12KeysPart1 :
    case6RowsForBlock12Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock12KeysPart1Item0 (case6BoolAndTrue case6SourceBlock12KeysPart1Item1 (case6BoolAndTrue case6SourceBlock12KeysPart1Item2 (case6BoolAndTrue case6SourceBlock12KeysPart1Item3 rfl))))

private theorem case6SourceBlock12RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry64.2))) && (((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry66.2)) && ((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry68.2)))) = true := by decide +kernel

theorem case6SourceBlock12RowsPart2Item0 : case6RowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock12KeysPart2Item0 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock12RowsPart2Item1 : case6RowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock12KeysPart2Item1 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock12RowsPart2Item2 : case6RowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock12KeysPart2Item2 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock12RowsPart2Item3 : case6RowOk ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock12KeysPart2Item3 : decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock12RowsPart2 : case6RowsForBlock12Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock12Part2, List.all_cons, List.all_nil, case6SourceBlock12RowsPart2Item0, case6SourceBlock12RowsPart2Item1, case6SourceBlock12RowsPart2Item2, case6SourceBlock12RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock12KeysPart2 :
    case6RowsForBlock12Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock12KeysPart2Item0 (case6BoolAndTrue case6SourceBlock12KeysPart2Item1 (case6BoolAndTrue case6SourceBlock12KeysPart2Item2 (case6BoolAndTrue case6SourceBlock12KeysPart2Item3 rfl))))

theorem case6SourceBlock12RowsPart3Item0 : case6RowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock12KeysPart3Item0 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock12RowsPart3Item1 : case6RowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock12KeysPart3Item1 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock12RowsPart3Item2 : case6RowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock12KeysPart3Item2 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock12RowsPart3Item3 : case6RowOk ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock12KeysPart3Item3 : decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock12RowsPart3 : case6RowsForBlock12Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock12Part3, List.all_cons, List.all_nil, case6SourceBlock12RowsPart3Item0, case6SourceBlock12RowsPart3Item1, case6SourceBlock12RowsPart3Item2, case6SourceBlock12RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock12KeysPart3 :
    case6RowsForBlock12Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock12KeysPart3Item0 (case6BoolAndTrue case6SourceBlock12KeysPart3Item1 (case6BoolAndTrue case6SourceBlock12KeysPart3Item2 (case6BoolAndTrue case6SourceBlock12KeysPart3Item3 rfl))))

private theorem case6SourceBlock12RowsPart4Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry69.2) && ((sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry70.2) && (sparseRow (case6LookupBlock case6BlockCache 12) case6BEntry75.2))) = true := by decide +kernel

theorem case6SourceBlock12RowsPart4Item0 : case6RowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock12RowsPart4Item0_batch).1)
theorem case6SourceBlock12KeysPart4Item0 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock12RowsPart4Item1 : case6RowOk ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart4Item0_batch).2).1)
theorem case6SourceBlock12KeysPart4Item1 : decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock12RowsPart4Item2 : case6RowOk ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock12RowsPart4Item0_batch).2).2)
theorem case6SourceBlock12KeysPart4Item2 : decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock12RowsPart4 : case6RowsForBlock12Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock12Part4, List.all_cons, List.all_nil, case6SourceBlock12RowsPart4Item0, case6SourceBlock12RowsPart4Item1, case6SourceBlock12RowsPart4Item2, Bool.true_and]

theorem case6SourceBlock12KeysPart4 :
    case6RowsForBlock12Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock12KeysPart4Item0 (case6BoolAndTrue case6SourceBlock12KeysPart4Item1 (case6BoolAndTrue case6SourceBlock12KeysPart4Item2 rfl)))

theorem case6SourceBlock12Rows :
    case6RangeCheck case6ActualBlockRowsOK 12 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock12.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock12RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock12RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock12RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock12RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock12RowsPart0 p hp

theorem case6SourceBlock12Keys :
    case6RangeCheck case6ActualBlockKeysOK 12 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock12KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock12KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock12KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock12KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock12KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock13Enum :
    case6RangeCheck case6RowBlockCheck 13 1 = true :=
  case6BoundedRows_check 13 (by decide +kernel)

private theorem case6SourceBlock13RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry60.2))) && (((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry64.2)))) = true := by decide +kernel

theorem case6SourceBlock13RowsPart0Item0 : case6RowOk ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock13KeysPart0Item0 : decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock13RowsPart0Item1 : case6RowOk ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock13KeysPart0Item1 : decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock13RowsPart0Item2 : case6RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock13KeysPart0Item2 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock13RowsPart0Item3 : case6RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock13KeysPart0Item3 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock13RowsPart0 : case6RowsForBlock13Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock13Part0, List.all_cons, List.all_nil, case6SourceBlock13RowsPart0Item0, case6SourceBlock13RowsPart0Item1, case6SourceBlock13RowsPart0Item2, case6SourceBlock13RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock13KeysPart0 :
    case6RowsForBlock13Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock13KeysPart0Item0 (case6BoolAndTrue case6SourceBlock13KeysPart0Item1 (case6BoolAndTrue case6SourceBlock13KeysPart0Item2 (case6BoolAndTrue case6SourceBlock13KeysPart0Item3 rfl))))

theorem case6SourceBlock13RowsPart1Item0 : case6RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock13KeysPart1Item0 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock13RowsPart1Item1 : case6RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock13KeysPart1Item1 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock13RowsPart1Item2 : case6RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock13KeysPart1Item2 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock13RowsPart1Item3 : case6RowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock13KeysPart1Item3 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock13RowsPart1 : case6RowsForBlock13Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock13Part1, List.all_cons, List.all_nil, case6SourceBlock13RowsPart1Item0, case6SourceBlock13RowsPart1Item1, case6SourceBlock13RowsPart1Item2, case6SourceBlock13RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock13KeysPart1 :
    case6RowsForBlock13Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock13KeysPart1Item0 (case6BoolAndTrue case6SourceBlock13KeysPart1Item1 (case6BoolAndTrue case6SourceBlock13KeysPart1Item2 (case6BoolAndTrue case6SourceBlock13KeysPart1Item3 rfl))))

private theorem case6SourceBlock13RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry65.2)) && ((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry67.2))) && (((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry68.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry72.2)) && ((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry70.2)))) = true := by decide +kernel

theorem case6SourceBlock13RowsPart2Item0 : case6RowOk ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock13KeysPart2Item0 : decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock13RowsPart2Item1 : case6RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock13KeysPart2Item1 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock13RowsPart2Item2 : case6RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock13KeysPart2Item2 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock13RowsPart2Item3 : case6RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock13KeysPart2Item3 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock13RowsPart2 : case6RowsForBlock13Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock13Part2, List.all_cons, List.all_nil, case6SourceBlock13RowsPart2Item0, case6SourceBlock13RowsPart2Item1, case6SourceBlock13RowsPart2Item2, case6SourceBlock13RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock13KeysPart2 :
    case6RowsForBlock13Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock13KeysPart2Item0 (case6BoolAndTrue case6SourceBlock13KeysPart2Item1 (case6BoolAndTrue case6SourceBlock13KeysPart2Item2 (case6BoolAndTrue case6SourceBlock13KeysPart2Item3 rfl))))

theorem case6SourceBlock13RowsPart3Item0 : case6RowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock13KeysPart3Item0 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock13RowsPart3Item1 : case6RowOk ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock13KeysPart3Item1 : decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock13RowsPart3Item2 : case6RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock13KeysPart3Item2 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock13RowsPart3Item3 : case6RowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock13KeysPart3Item3 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock13RowsPart3 : case6RowsForBlock13Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock13Part3, List.all_cons, List.all_nil, case6SourceBlock13RowsPart3Item0, case6SourceBlock13RowsPart3Item1, case6SourceBlock13RowsPart3Item2, case6SourceBlock13RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock13KeysPart3 :
    case6RowsForBlock13Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock13KeysPart3Item0 (case6BoolAndTrue case6SourceBlock13KeysPart3Item1 (case6BoolAndTrue case6SourceBlock13KeysPart3Item2 (case6BoolAndTrue case6SourceBlock13KeysPart3Item3 rfl))))

private theorem case6SourceBlock13RowsPart4Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry73.2) && ((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry74.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry75.2))) && ((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry81.2) && ((sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry82.2) && (sparseRow (case6LookupBlock case6BlockCache 13) case6BEntry83.2)))) = true := by decide +kernel

theorem case6SourceBlock13RowsPart4Item0 : case6RowOk ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart4Item0_batch).1).1)
theorem case6SourceBlock13KeysPart4Item0 : decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock13RowsPart4Item1 : case6RowOk ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock13KeysPart4Item1 : decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock13RowsPart4Item2 : case6RowOk ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock13KeysPart4Item2 : decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock13RowsPart4Item3 : case6RowOk ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart4Item0_batch).2).1)
theorem case6SourceBlock13KeysPart4Item3 : decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock13RowsPart4 : case6RowsForBlock13Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock13Part4, List.all_cons, List.all_nil, case6SourceBlock13RowsPart4Item0, case6SourceBlock13RowsPart4Item1, case6SourceBlock13RowsPart4Item2, case6SourceBlock13RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock13KeysPart4 :
    case6RowsForBlock13Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock13KeysPart4Item0 (case6BoolAndTrue case6SourceBlock13KeysPart4Item1 (case6BoolAndTrue case6SourceBlock13KeysPart4Item2 (case6BoolAndTrue case6SourceBlock13KeysPart4Item3 rfl))))

theorem case6SourceBlock13RowsPart5Item0 : case6RowOk ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock13KeysPart5Item0 : decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock13RowsPart5Item1 : case6RowOk ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock13RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock13KeysPart5Item1 : decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock13RowsPart5 : case6RowsForBlock13Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock13Part5, List.all_cons, List.all_nil, case6SourceBlock13RowsPart5Item0, case6SourceBlock13RowsPart5Item1, Bool.true_and]

theorem case6SourceBlock13KeysPart5 :
    case6RowsForBlock13Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock13KeysPart5Item0 (case6BoolAndTrue case6SourceBlock13KeysPart5Item1 rfl))

theorem case6SourceBlock13Rows :
    case6RangeCheck case6ActualBlockRowsOK 13 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock13.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock13RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock13RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock13RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock13RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock13RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock13RowsPart0 p hp

theorem case6SourceBlock13Keys :
    case6RangeCheck case6ActualBlockKeysOK 13 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock13KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock13KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock13KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock13KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock13KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock13KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock14Enum :
    case6RangeCheck case6RowBlockCheck 14 1 = true :=
  case6BoundedRows_check 14 (by decide +kernel)

private theorem case6SourceBlock14RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry62.2))) && (((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry64.2)) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry77.2)))) = true := by decide +kernel

theorem case6SourceBlock14RowsPart0Item0 : case6RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock14KeysPart0Item0 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock14RowsPart0Item1 : case6RowOk ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock14KeysPart0Item1 : decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock14RowsPart0Item2 : case6RowOk ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock14KeysPart0Item2 : decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock14RowsPart0Item3 : case6RowOk ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).1).2).2)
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
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock14KeysPart1Item0 : decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock14RowsPart1Item1 : case6RowOk ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock14KeysPart1Item1 : decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock14RowsPart1Item2 : case6RowOk ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock14KeysPart1Item2 : decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock14RowsPart1Item3 : case6RowOk ((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock14KeysPart1Item3 : decide (((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock14RowsPart1 : case6RowsForBlock14Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part1, List.all_cons, List.all_nil, case6SourceBlock14RowsPart1Item0, case6SourceBlock14RowsPart1Item1, case6SourceBlock14RowsPart1Item2, case6SourceBlock14RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart1 :
    case6RowsForBlock14Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart1Item0 (case6BoolAndTrue case6SourceBlock14KeysPart1Item1 (case6BoolAndTrue case6SourceBlock14KeysPart1Item2 (case6BoolAndTrue case6SourceBlock14KeysPart1Item3 rfl))))

private theorem case6SourceBlock14RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry66.2)) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry68.2))) && (((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry72.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry78.2)) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry70.2)))) = true := by decide +kernel

theorem case6SourceBlock14RowsPart2Item0 : case6RowOk ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock14KeysPart2Item0 : decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock14RowsPart2Item1 : case6RowOk ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock14KeysPart2Item1 : decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock14RowsPart2Item2 : case6RowOk ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock14KeysPart2Item2 : decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock14RowsPart2Item3 : case6RowOk ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).1).2).2)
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
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock14KeysPart3Item0 : decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock14RowsPart3Item1 : case6RowOk ((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock14KeysPart3Item1 : decide (((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock14RowsPart3Item2 : case6RowOk ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock14KeysPart3Item2 : decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock14RowsPart3Item3 : case6RowOk ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock14KeysPart3Item3 : decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock14RowsPart3 : case6RowsForBlock14Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part3, List.all_cons, List.all_nil, case6SourceBlock14RowsPart3Item0, case6SourceBlock14RowsPart3Item1, case6SourceBlock14RowsPart3Item2, case6SourceBlock14RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart3 :
    case6RowsForBlock14Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart3Item0 (case6BoolAndTrue case6SourceBlock14KeysPart3Item1 (case6BoolAndTrue case6SourceBlock14KeysPart3Item2 (case6BoolAndTrue case6SourceBlock14KeysPart3Item3 rfl))))

private theorem case6SourceBlock14RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry73.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry79.2)) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry74.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry80.2))) && (((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry81.2)) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry82.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry90.2)))) = true := by decide +kernel

theorem case6SourceBlock14RowsPart4Item0 : case6RowOk ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock14KeysPart4Item0 : decide (((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock14RowsPart4Item1 : case6RowOk ((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock14KeysPart4Item1 : decide (((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock14RowsPart4Item2 : case6RowOk ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock14KeysPart4Item2 : decide (((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock14RowsPart4Item3 : case6RowOk ((14,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).1).2).2)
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
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock14KeysPart5Item0 : decide (((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock14RowsPart5Item1 : case6RowOk ((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock14KeysPart5Item1 : decide (((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock14RowsPart5Item2 : case6RowOk ((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock14KeysPart5Item2 : decide (((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock14RowsPart5Item3 : case6RowOk ((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock14KeysPart5Item3 : decide (((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock14RowsPart5 : case6RowsForBlock14Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock14Part5, List.all_cons, List.all_nil, case6SourceBlock14RowsPart5Item0, case6SourceBlock14RowsPart5Item1, case6SourceBlock14RowsPart5Item2, case6SourceBlock14RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock14KeysPart5 :
    case6RowsForBlock14Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock14KeysPart5Item0 (case6BoolAndTrue case6SourceBlock14KeysPart5Item1 (case6BoolAndTrue case6SourceBlock14KeysPart5Item2 (case6BoolAndTrue case6SourceBlock14KeysPart5Item3 rfl))))

private theorem case6SourceBlock14RowsPart6Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry91.2) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry83.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry92.2))) && (((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry93.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry94.2)) && ((sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry95.2) && (sparseRow (case6LookupBlock case6BlockCache 14) case6BEntry110.2)))) = true := by decide +kernel

theorem case6SourceBlock14RowsPart6Item0 : case6RowOk ((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart6Item0_batch).1).1)
theorem case6SourceBlock14KeysPart6Item0 : decide (((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock14RowsPart6Item1 : case6RowOk ((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock14KeysPart6Item1 : decide (((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock14RowsPart6Item2 : case6RowOk ((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock14KeysPart6Item2 : decide (((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock14RowsPart6Item3 : case6RowOk ((14,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart6Item0_batch).2).1).1)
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
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock14KeysPart7Item0 : decide (((14,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock14RowsPart7Item1 : case6RowOk ((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock14KeysPart7Item1 : decide (((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((14,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock14RowsPart7Item2 : case6RowOk ((14,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((14,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock14RowsPart6Item0_batch).2).2).2)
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

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock15Enum :
    case6RangeCheck case6RowBlockCheck 15 1 = true :=
  case6BoundedRows_check 15 (by decide +kernel)

private theorem case6SourceBlock15RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry6.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry10.2)))) = true := by decide +kernel

theorem case6SourceBlock15RowsPart0Item0 : case6RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock15KeysPart0Item0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock15RowsPart0Item1 : case6RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock15KeysPart0Item1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock15RowsPart0Item2 : case6RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock15KeysPart0Item2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock15RowsPart0Item3 : case6RowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).1).2).2)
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
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock15KeysPart1Item0 : decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock15RowsPart1Item1 : case6RowOk ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock15KeysPart1Item1 : decide (((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock15RowsPart1Item2 : case6RowOk ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock15KeysPart1Item2 : decide (((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock15RowsPart1Item3 : case6RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock15KeysPart1Item3 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock15RowsPart1 : case6RowsForBlock15Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part1, List.all_cons, List.all_nil, case6SourceBlock15RowsPart1Item0, case6SourceBlock15RowsPart1Item1, case6SourceBlock15RowsPart1Item2, case6SourceBlock15RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart1 :
    case6RowsForBlock15Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart1Item0 (case6BoolAndTrue case6SourceBlock15KeysPart1Item1 (case6BoolAndTrue case6SourceBlock15KeysPart1Item2 (case6BoolAndTrue case6SourceBlock15KeysPart1Item3 rfl))))

private theorem case6SourceBlock15RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry11.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry12.2)) && ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry13.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry14.2))) && (((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry19.2)) && ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry20.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry24.2)))) = true := by decide +kernel

theorem case6SourceBlock15RowsPart2Item0 : case6RowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock15KeysPart2Item0 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock15RowsPart2Item1 : case6RowOk ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock15KeysPart2Item1 : decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock15RowsPart2Item2 : case6RowOk ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock15KeysPart2Item2 : decide (((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock15RowsPart2Item3 : case6RowOk ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).1).2).2)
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
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock15KeysPart3Item0 : decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock15RowsPart3Item1 : case6RowOk ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock15KeysPart3Item1 : decide (((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock15RowsPart3Item2 : case6RowOk ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock15KeysPart3Item2 : decide (((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock15RowsPart3Item3 : case6RowOk ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock15KeysPart3Item3 : decide (((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock15RowsPart3 : case6RowsForBlock15Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part3, List.all_cons, List.all_nil, case6SourceBlock15RowsPart3Item0, case6SourceBlock15RowsPart3Item1, case6SourceBlock15RowsPart3Item2, case6SourceBlock15RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart3 :
    case6RowsForBlock15Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart3Item0 (case6BoolAndTrue case6SourceBlock15KeysPart3Item1 (case6BoolAndTrue case6SourceBlock15KeysPart3Item2 (case6BoolAndTrue case6SourceBlock15KeysPart3Item3 rfl))))

private theorem case6SourceBlock15RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry30.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry31.2)) && ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry32.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry33.2))) && (((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry37.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry38.2)) && ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry46.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry59.2)))) = true := by decide +kernel

theorem case6SourceBlock15RowsPart4Item0 : case6RowOk ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock15KeysPart4Item0 : decide (((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock15RowsPart4Item1 : case6RowOk ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock15KeysPart4Item1 : decide (((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock15RowsPart4Item2 : case6RowOk ((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock15KeysPart4Item2 : decide (((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock15RowsPart4Item3 : case6RowOk ((15,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).1).2).2)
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
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock15KeysPart5Item0 : decide (((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock15RowsPart5Item1 : case6RowOk ((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock15KeysPart5Item1 : decide (((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38 (by decide))

theorem case6SourceBlock15RowsPart5Item2 : case6RowOk ((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock15KeysPart5Item2 : decide (((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46 (by decide))

theorem case6SourceBlock15RowsPart5Item3 : case6RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock15KeysPart5Item3 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock15RowsPart5 : case6RowsForBlock15Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock15Part5, List.all_cons, List.all_nil, case6SourceBlock15RowsPart5Item0, case6SourceBlock15RowsPart5Item1, case6SourceBlock15RowsPart5Item2, case6SourceBlock15RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock15KeysPart5 :
    case6RowsForBlock15Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock15KeysPart5Item0 (case6BoolAndTrue case6SourceBlock15KeysPart5Item1 (case6BoolAndTrue case6SourceBlock15KeysPart5Item2 (case6BoolAndTrue case6SourceBlock15KeysPart5Item3 rfl))))

private theorem case6SourceBlock15RowsPart6Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry60.2) && ((sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 15) case6BEntry65.2))) = true := by decide +kernel

theorem case6SourceBlock15RowsPart6Item0 : case6RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock15RowsPart6Item0_batch).1)
theorem case6SourceBlock15KeysPart6Item0 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock15RowsPart6Item1 : case6RowOk ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart6Item0_batch).2).1)
theorem case6SourceBlock15KeysPart6Item1 : decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock15RowsPart6Item2 : case6RowOk ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock15RowsPart6Item0_batch).2).2)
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

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock16Enum :
    case6RangeCheck case6RowBlockCheck 16 1 = true :=
  case6BoundedRows_check 16 (by decide +kernel)

private theorem case6SourceBlock16RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry10.2)) && ((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry11.2) && (sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry12.2)))) = true := by decide +kernel

theorem case6SourceBlock16RowsPart0Item0 : case6RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock16KeysPart0Item0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock16RowsPart0Item1 : case6RowOk ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock16KeysPart0Item1 : decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock16RowsPart0Item2 : case6RowOk ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock16KeysPart0Item2 : decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock16RowsPart0Item3 : case6RowOk ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock16KeysPart0Item3 : decide (((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock16RowsPart0 : case6RowsForBlock16Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part0, List.all_cons, List.all_nil, case6SourceBlock16RowsPart0Item0, case6SourceBlock16RowsPart0Item1, case6SourceBlock16RowsPart0Item2, case6SourceBlock16RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock16KeysPart0 :
    case6RowsForBlock16Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart0Item0 (case6BoolAndTrue case6SourceBlock16KeysPart0Item1 (case6BoolAndTrue case6SourceBlock16KeysPart0Item2 (case6BoolAndTrue case6SourceBlock16KeysPart0Item3 rfl))))

theorem case6SourceBlock16RowsPart1Item0 : case6RowOk ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock16KeysPart1Item0 : decide (((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock16RowsPart1Item1 : case6RowOk ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock16KeysPart1Item1 : decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock16RowsPart1Item2 : case6RowOk ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock16KeysPart1Item2 : decide (((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock16RowsPart1Item3 : case6RowOk ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock16KeysPart1Item3 : decide (((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock16RowsPart1 : case6RowsForBlock16Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part1, List.all_cons, List.all_nil, case6SourceBlock16RowsPart1Item0, case6SourceBlock16RowsPart1Item1, case6SourceBlock16RowsPart1Item2, case6SourceBlock16RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock16KeysPart1 :
    case6RowsForBlock16Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart1Item0 (case6BoolAndTrue case6SourceBlock16KeysPart1Item1 (case6BoolAndTrue case6SourceBlock16KeysPart1Item2 (case6BoolAndTrue case6SourceBlock16KeysPart1Item3 rfl))))

private theorem case6SourceBlock16RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry18.2) && ((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry60.2))) && (((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 16) case6BEntry66.2)))) = true := by decide +kernel

theorem case6SourceBlock16RowsPart2Item0 : case6RowOk ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart2Item0_batch).1).1)
theorem case6SourceBlock16KeysPart2Item0 : decide (((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock16RowsPart2Item1 : case6RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock16KeysPart2Item1 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock16RowsPart2Item2 : case6RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock16KeysPart2Item2 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock16RowsPart2Item3 : case6RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock16KeysPart2Item3 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock16RowsPart2 : case6RowsForBlock16Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part2, List.all_cons, List.all_nil, case6SourceBlock16RowsPart2Item0, case6SourceBlock16RowsPart2Item1, case6SourceBlock16RowsPart2Item2, case6SourceBlock16RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock16KeysPart2 :
    case6RowsForBlock16Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart2Item0 (case6BoolAndTrue case6SourceBlock16KeysPart2Item1 (case6BoolAndTrue case6SourceBlock16KeysPart2Item2 (case6BoolAndTrue case6SourceBlock16KeysPart2Item3 rfl))))

theorem case6SourceBlock16RowsPart3Item0 : case6RowOk ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock16KeysPart3Item0 : decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock16RowsPart3Item1 : case6RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock16KeysPart3Item1 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock16RowsPart3Item2 : case6RowOk ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock16RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock16KeysPart3Item2 : decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock16RowsPart3 : case6RowsForBlock16Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock16Part3, List.all_cons, List.all_nil, case6SourceBlock16RowsPart3Item0, case6SourceBlock16RowsPart3Item1, case6SourceBlock16RowsPart3Item2, Bool.true_and]

theorem case6SourceBlock16KeysPart3 :
    case6RowsForBlock16Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock16KeysPart3Item0 (case6BoolAndTrue case6SourceBlock16KeysPart3Item1 (case6BoolAndTrue case6SourceBlock16KeysPart3Item2 rfl)))

theorem case6SourceBlock16Rows :
    case6RangeCheck case6ActualBlockRowsOK 16 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock16.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock16RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock16RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock16RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock16RowsPart0 p hp

theorem case6SourceBlock16Keys :
    case6RangeCheck case6ActualBlockKeysOK 16 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock16.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock16KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock16KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock16KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock16KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock17Enum :
    case6RangeCheck case6RowBlockCheck 17 1 = true :=
  case6BoundedRows_check 17 (by decide +kernel)

private theorem case6SourceBlock17RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry10.2))) && (((sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry62.2)))) = true := by decide +kernel

theorem case6SourceBlock17RowsPart0Item0 : case6RowOk ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock17KeysPart0Item0 : decide (((17,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock17RowsPart0Item1 : case6RowOk ((17,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock17KeysPart0Item1 : decide (((17,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock17RowsPart0Item2 : case6RowOk ((17,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock17KeysPart0Item2 : decide (((17,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock17RowsPart0Item3 : case6RowOk ((17,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock17KeysPart0Item3 : decide (((17,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock17RowsPart0 : case6RowsForBlock17Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock17Part0, List.all_cons, List.all_nil, case6SourceBlock17RowsPart0Item0, case6SourceBlock17RowsPart0Item1, case6SourceBlock17RowsPart0Item2, case6SourceBlock17RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock17KeysPart0 :
    case6RowsForBlock17Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock17KeysPart0Item0 (case6BoolAndTrue case6SourceBlock17KeysPart0Item1 (case6BoolAndTrue case6SourceBlock17KeysPart0Item2 (case6BoolAndTrue case6SourceBlock17KeysPart0Item3 rfl))))

theorem case6SourceBlock17RowsPart1Item0 : case6RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock17KeysPart1Item0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock17RowsPart1Item1 : case6RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock17KeysPart1Item1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock17RowsPart1Item2 : case6RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock17KeysPart1Item2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock17RowsPart1Item3 : case6RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock17KeysPart1Item3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock17RowsPart1 : case6RowsForBlock17Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock17Part1, List.all_cons, List.all_nil, case6SourceBlock17RowsPart1Item0, case6SourceBlock17RowsPart1Item1, case6SourceBlock17RowsPart1Item2, case6SourceBlock17RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock17KeysPart1 :
    case6RowsForBlock17Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock17KeysPart1Item0 (case6BoolAndTrue case6SourceBlock17KeysPart1Item1 (case6BoolAndTrue case6SourceBlock17KeysPart1Item2 (case6BoolAndTrue case6SourceBlock17KeysPart1Item3 rfl))))

private theorem case6SourceBlock17RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry65.2)) && ((sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry66.2) && ((sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 17) case6BEntry69.2)))) = true := by decide +kernel

theorem case6SourceBlock17RowsPart2Item0 : case6RowOk ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart2Item0_batch).1).1)
theorem case6SourceBlock17KeysPart2Item0 : decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock17RowsPart2Item1 : case6RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart2Item0_batch).1).2)
theorem case6SourceBlock17KeysPart2Item1 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock17RowsPart2Item2 : case6RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart2Item0_batch).2).1)
theorem case6SourceBlock17KeysPart2Item2 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock17RowsPart2Item3 : case6RowOk ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock17KeysPart2Item3 : decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock17RowsPart2 : case6RowsForBlock17Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock17Part2, List.all_cons, List.all_nil, case6SourceBlock17RowsPart2Item0, case6SourceBlock17RowsPart2Item1, case6SourceBlock17RowsPart2Item2, case6SourceBlock17RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock17KeysPart2 :
    case6RowsForBlock17Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock17KeysPart2Item0 (case6BoolAndTrue case6SourceBlock17KeysPart2Item1 (case6BoolAndTrue case6SourceBlock17KeysPart2Item2 (case6BoolAndTrue case6SourceBlock17KeysPart2Item3 rfl))))

theorem case6SourceBlock17RowsPart3Item0 : case6RowOk ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock17RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock17KeysPart3Item0 : decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock17RowsPart3 : case6RowsForBlock17Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock17Part3, List.all_cons, List.all_nil, case6SourceBlock17RowsPart3Item0, Bool.true_and]

theorem case6SourceBlock17KeysPart3 :
    case6RowsForBlock17Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock17KeysPart3Item0 rfl)

theorem case6SourceBlock17Rows :
    case6RangeCheck case6ActualBlockRowsOK 17 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock17.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock17RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock17RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock17RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock17RowsPart0 p hp

theorem case6SourceBlock17Keys :
    case6RangeCheck case6ActualBlockKeysOK 17 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock17.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock17KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock17KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock17KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock17KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
