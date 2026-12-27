module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock20Enum :
    case7RangeCheck case7RowBlockCheck 20 1 = true :=
  case7BoundedRows_check 20 (by decide +kernel)

private theorem case7SourceBlock20RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry12.2)) && ((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry66.2)))) = true := by decide +kernel

theorem case7SourceBlock20RowsPart0Item0 : case7RowOk ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock20KeysPart0Item0 : decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock20RowsPart0Item1 : case7RowOk ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock20KeysPart0Item1 : decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock20RowsPart0Item2 : case7RowOk ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock20KeysPart0Item2 : decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock20RowsPart0Item3 : case7RowOk ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock20KeysPart0Item3 : decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock20RowsPart0 : case7RowsForBlock20Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock20Part0, List.all_cons, List.all_nil, case7SourceBlock20RowsPart0Item0, case7SourceBlock20RowsPart0Item1, case7SourceBlock20RowsPart0Item2, case7SourceBlock20RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock20KeysPart0 :
    case7RowsForBlock20Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock20KeysPart0Item0 (case7BoolAndTrue case7SourceBlock20KeysPart0Item1 (case7BoolAndTrue case7SourceBlock20KeysPart0Item2 (case7BoolAndTrue case7SourceBlock20KeysPart0Item3 rfl))))

theorem case7SourceBlock20RowsPart1Item0 : case7RowOk ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock20KeysPart1Item0 : decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock20RowsPart1Item1 : case7RowOk ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock20KeysPart1Item1 : decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock20RowsPart1Item2 : case7RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock20KeysPart1Item2 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock20RowsPart1Item3 : case7RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock20KeysPart1Item3 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock20RowsPart1 : case7RowsForBlock20Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock20Part1, List.all_cons, List.all_nil, case7SourceBlock20RowsPart1Item0, case7SourceBlock20RowsPart1Item1, case7SourceBlock20RowsPart1Item2, case7SourceBlock20RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock20KeysPart1 :
    case7RowsForBlock20Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock20KeysPart1Item0 (case7BoolAndTrue case7SourceBlock20KeysPart1Item1 (case7BoolAndTrue case7SourceBlock20KeysPart1Item2 (case7BoolAndTrue case7SourceBlock20KeysPart1Item3 rfl))))

private theorem case7SourceBlock20RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry68.2)) && ((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry70.2))) && (((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry73.2)) && ((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry75.2)))) = true := by decide +kernel

theorem case7SourceBlock20RowsPart2Item0 : case7RowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock20KeysPart2Item0 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock20RowsPart2Item1 : case7RowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock20KeysPart2Item1 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock20RowsPart2Item2 : case7RowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock20KeysPart2Item2 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock20RowsPart2Item3 : case7RowOk ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock20KeysPart2Item3 : decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock20RowsPart2 : case7RowsForBlock20Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock20Part2, List.all_cons, List.all_nil, case7SourceBlock20RowsPart2Item0, case7SourceBlock20RowsPart2Item1, case7SourceBlock20RowsPart2Item2, case7SourceBlock20RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock20KeysPart2 :
    case7RowsForBlock20Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock20KeysPart2Item0 (case7BoolAndTrue case7SourceBlock20KeysPart2Item1 (case7BoolAndTrue case7SourceBlock20KeysPart2Item2 (case7BoolAndTrue case7SourceBlock20KeysPart2Item3 rfl))))

theorem case7SourceBlock20RowsPart3Item0 : case7RowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock20KeysPart3Item0 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock20RowsPart3Item1 : case7RowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock20KeysPart3Item1 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock20RowsPart3Item2 : case7RowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock20KeysPart3Item2 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock20RowsPart3Item3 : case7RowOk ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock20RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock20KeysPart3Item3 : decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock20RowsPart3 : case7RowsForBlock20Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock20Part3, List.all_cons, List.all_nil, case7SourceBlock20RowsPart3Item0, case7SourceBlock20RowsPart3Item1, case7SourceBlock20RowsPart3Item2, case7SourceBlock20RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock20KeysPart3 :
    case7RowsForBlock20Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock20KeysPart3Item0 (case7BoolAndTrue case7SourceBlock20KeysPart3Item1 (case7BoolAndTrue case7SourceBlock20KeysPart3Item2 (case7BoolAndTrue case7SourceBlock20KeysPart3Item3 rfl))))

private theorem case7SourceBlock20RowsPart4Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 20) case7BEntry78.2)) = true := by decide +kernel

theorem case7SourceBlock20RowsPart4Item0 : case7RowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock20RowsPart4Item0_batch).1)
theorem case7SourceBlock20KeysPart4Item0 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock20RowsPart4Item1 : case7RowOk ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock20RowsPart4Item0_batch).2)
theorem case7SourceBlock20KeysPart4Item1 : decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock20RowsPart4 : case7RowsForBlock20Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock20Part4, List.all_cons, List.all_nil, case7SourceBlock20RowsPart4Item0, case7SourceBlock20RowsPart4Item1, Bool.true_and]

theorem case7SourceBlock20KeysPart4 :
    case7RowsForBlock20Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock20KeysPart4Item0 (case7BoolAndTrue case7SourceBlock20KeysPart4Item1 rfl))

theorem case7SourceBlock20Rows :
    case7RangeCheck case7ActualBlockRowsOK 20 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock20.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock20RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock20RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock20RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock20RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock20RowsPart0 p hp

theorem case7SourceBlock20Keys :
    case7RangeCheck case7ActualBlockKeysOK 20 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock20.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock20KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock20KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock20KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock20KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock20KeysPart0 p hp


theorem case7SourceBlock21Enum :
    case7RangeCheck case7RowBlockCheck 21 1 = true :=
  case7BoundedRows_check 21 (by decide +kernel)

private theorem case7SourceBlock21RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry66.2))) && (((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry68.2)) && ((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry70.2)))) = true := by decide +kernel

theorem case7SourceBlock21RowsPart0Item0 : case7RowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock21KeysPart0Item0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock21RowsPart0Item1 : case7RowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock21KeysPart0Item1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock21RowsPart0Item2 : case7RowOk ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock21KeysPart0Item2 : decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock21RowsPart0Item3 : case7RowOk ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock21KeysPart0Item3 : decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock21RowsPart0 : case7RowsForBlock21Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock21Part0, List.all_cons, List.all_nil, case7SourceBlock21RowsPart0Item0, case7SourceBlock21RowsPart0Item1, case7SourceBlock21RowsPart0Item2, case7SourceBlock21RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock21KeysPart0 :
    case7RowsForBlock21Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock21KeysPart0Item0 (case7BoolAndTrue case7SourceBlock21KeysPart0Item1 (case7BoolAndTrue case7SourceBlock21KeysPart0Item2 (case7BoolAndTrue case7SourceBlock21KeysPart0Item3 rfl))))

theorem case7SourceBlock21RowsPart1Item0 : case7RowOk ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock21KeysPart1Item0 : decide (((21,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock21RowsPart1Item1 : case7RowOk ((21,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock21KeysPart1Item1 : decide (((21,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock21RowsPart1Item2 : case7RowOk ((21,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock21KeysPart1Item2 : decide (((21,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock21RowsPart1Item3 : case7RowOk ((21,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock21KeysPart1Item3 : decide (((21,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock21RowsPart1 : case7RowsForBlock21Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock21Part1, List.all_cons, List.all_nil, case7SourceBlock21RowsPart1Item0, case7SourceBlock21RowsPart1Item1, case7SourceBlock21RowsPart1Item2, case7SourceBlock21RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock21KeysPart1 :
    case7RowsForBlock21Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock21KeysPart1Item0 (case7BoolAndTrue case7SourceBlock21KeysPart1Item1 (case7BoolAndTrue case7SourceBlock21KeysPart1Item2 (case7BoolAndTrue case7SourceBlock21KeysPart1Item3 rfl))))

private theorem case7SourceBlock21RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry74.2))) && (((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry76.2)) && ((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry78.2)))) = true := by decide +kernel

theorem case7SourceBlock21RowsPart2Item0 : case7RowOk ((21,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock21KeysPart2Item0 : decide (((21,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock21RowsPart2Item1 : case7RowOk ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock21KeysPart2Item1 : decide (((21,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock21RowsPart2Item2 : case7RowOk ((21,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock21KeysPart2Item2 : decide (((21,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock21RowsPart2Item3 : case7RowOk ((21,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock21KeysPart2Item3 : decide (((21,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock21RowsPart2 : case7RowsForBlock21Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock21Part2, List.all_cons, List.all_nil, case7SourceBlock21RowsPart2Item0, case7SourceBlock21RowsPart2Item1, case7SourceBlock21RowsPart2Item2, case7SourceBlock21RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock21KeysPart2 :
    case7RowsForBlock21Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock21KeysPart2Item0 (case7BoolAndTrue case7SourceBlock21KeysPart2Item1 (case7BoolAndTrue case7SourceBlock21KeysPart2Item2 (case7BoolAndTrue case7SourceBlock21KeysPart2Item3 rfl))))

theorem case7SourceBlock21RowsPart3Item0 : case7RowOk ((21,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock21KeysPart3Item0 : decide (((21,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock21RowsPart3Item1 : case7RowOk ((21,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock21KeysPart3Item1 : decide (((21,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock21RowsPart3Item2 : case7RowOk ((21,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock21KeysPart3Item2 : decide (((21,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock21RowsPart3Item3 : case7RowOk ((21,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock21KeysPart3Item3 : decide (((21,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock21RowsPart3 : case7RowsForBlock21Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock21Part3, List.all_cons, List.all_nil, case7SourceBlock21RowsPart3Item0, case7SourceBlock21RowsPart3Item1, case7SourceBlock21RowsPart3Item2, case7SourceBlock21RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock21KeysPart3 :
    case7RowsForBlock21Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock21KeysPart3Item0 (case7BoolAndTrue case7SourceBlock21KeysPart3Item1 (case7BoolAndTrue case7SourceBlock21KeysPart3Item2 (case7BoolAndTrue case7SourceBlock21KeysPart3Item3 rfl))))

private theorem case7SourceBlock21RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry80.2)) && ((sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 21) case7BEntry93.2))) = true := by decide +kernel

theorem case7SourceBlock21RowsPart4Item0 : case7RowOk ((21,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart4Item0_batch).1).1)
theorem case7SourceBlock21KeysPart4Item0 : decide (((21,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock21RowsPart4Item1 : case7RowOk ((21,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart4Item0_batch).1).2)
theorem case7SourceBlock21KeysPart4Item1 : decide (((21,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock21RowsPart4Item2 : case7RowOk ((21,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart4Item0_batch).2).1)
theorem case7SourceBlock21KeysPart4Item2 : decide (((21,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock21RowsPart4Item3 : case7RowOk ((21,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((21,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock21RowsPart4Item0_batch).2).2)
theorem case7SourceBlock21KeysPart4Item3 : decide (((21,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((21,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock21RowsPart4 : case7RowsForBlock21Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock21Part4, List.all_cons, List.all_nil, case7SourceBlock21RowsPart4Item0, case7SourceBlock21RowsPart4Item1, case7SourceBlock21RowsPart4Item2, case7SourceBlock21RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock21KeysPart4 :
    case7RowsForBlock21Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((21,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock21KeysPart4Item0 (case7BoolAndTrue case7SourceBlock21KeysPart4Item1 (case7BoolAndTrue case7SourceBlock21KeysPart4Item2 (case7BoolAndTrue case7SourceBlock21KeysPart4Item3 rfl))))

theorem case7SourceBlock21Rows :
    case7RangeCheck case7ActualBlockRowsOK 21 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock21.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock21RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock21RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock21RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock21RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock21RowsPart0 p hp

theorem case7SourceBlock21Keys :
    case7RangeCheck case7ActualBlockKeysOK 21 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock21.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock21KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock21KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock21KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock21KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock21KeysPart0 p hp


theorem case7SourceBlock22Enum :
    case7RangeCheck case7RowBlockCheck 22 1 = true :=
  case7BoundedRows_check 22 (by decide +kernel)

private theorem case7SourceBlock22RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry82.2)))) = true := by decide +kernel

theorem case7SourceBlock22RowsPart0Item0 : case7RowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock22KeysPart0Item0 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock22RowsPart0Item1 : case7RowOk ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock22KeysPart0Item1 : decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock22RowsPart0Item2 : case7RowOk ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock22KeysPart0Item2 : decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock22RowsPart0Item3 : case7RowOk ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock22KeysPart0Item3 : decide (((22,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock22RowsPart0 : case7RowsForBlock22Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock22Part0, List.all_cons, List.all_nil, case7SourceBlock22RowsPart0Item0, case7SourceBlock22RowsPart0Item1, case7SourceBlock22RowsPart0Item2, case7SourceBlock22RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock22KeysPart0 :
    case7RowsForBlock22Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock22KeysPart0Item0 (case7BoolAndTrue case7SourceBlock22KeysPart0Item1 (case7BoolAndTrue case7SourceBlock22KeysPart0Item2 (case7BoolAndTrue case7SourceBlock22KeysPart0Item3 rfl))))

theorem case7SourceBlock22RowsPart1Item0 : case7RowOk ((22,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock22KeysPart1Item0 : decide (((22,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock22RowsPart1Item1 : case7RowOk ((22,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock22KeysPart1Item1 : decide (((22,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock22RowsPart1Item2 : case7RowOk ((22,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock22KeysPart1Item2 : decide (((22,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock22RowsPart1Item3 : case7RowOk ((22,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock22KeysPart1Item3 : decide (((22,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock22RowsPart1 : case7RowsForBlock22Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock22Part1, List.all_cons, List.all_nil, case7SourceBlock22RowsPart1Item0, case7SourceBlock22RowsPart1Item1, case7SourceBlock22RowsPart1Item2, case7SourceBlock22RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock22KeysPart1 :
    case7RowsForBlock22Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock22KeysPart1Item0 (case7BoolAndTrue case7SourceBlock22KeysPart1Item1 (case7BoolAndTrue case7SourceBlock22KeysPart1Item2 (case7BoolAndTrue case7SourceBlock22KeysPart1Item3 rfl))))

private theorem case7SourceBlock22RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry73.2)) && ((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry75.2))) && (((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry83.2)) && ((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry78.2)))) = true := by decide +kernel

theorem case7SourceBlock22RowsPart2Item0 : case7RowOk ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock22KeysPart2Item0 : decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock22RowsPart2Item1 : case7RowOk ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock22KeysPart2Item1 : decide (((22,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock22RowsPart2Item2 : case7RowOk ((22,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock22KeysPart2Item2 : decide (((22,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock22RowsPart2Item3 : case7RowOk ((22,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock22KeysPart2Item3 : decide (((22,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock22RowsPart2 : case7RowsForBlock22Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock22Part2, List.all_cons, List.all_nil, case7SourceBlock22RowsPart2Item0, case7SourceBlock22RowsPart2Item1, case7SourceBlock22RowsPart2Item2, case7SourceBlock22RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock22KeysPart2 :
    case7RowsForBlock22Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock22KeysPart2Item0 (case7BoolAndTrue case7SourceBlock22KeysPart2Item1 (case7BoolAndTrue case7SourceBlock22KeysPart2Item2 (case7BoolAndTrue case7SourceBlock22KeysPart2Item3 rfl))))

theorem case7SourceBlock22RowsPart3Item0 : case7RowOk ((22,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock22KeysPart3Item0 : decide (((22,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock22RowsPart3Item1 : case7RowOk ((22,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock22KeysPart3Item1 : decide (((22,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock22RowsPart3Item2 : case7RowOk ((22,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock22KeysPart3Item2 : decide (((22,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock22RowsPart3Item3 : case7RowOk ((22,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock22KeysPart3Item3 : decide (((22,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock22RowsPart3 : case7RowsForBlock22Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock22Part3, List.all_cons, List.all_nil, case7SourceBlock22RowsPart3Item0, case7SourceBlock22RowsPart3Item1, case7SourceBlock22RowsPart3Item2, case7SourceBlock22RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock22KeysPart3 :
    case7RowsForBlock22Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock22KeysPart3Item0 (case7BoolAndTrue case7SourceBlock22KeysPart3Item1 (case7BoolAndTrue case7SourceBlock22KeysPart3Item2 (case7BoolAndTrue case7SourceBlock22KeysPart3Item3 rfl))))

private theorem case7SourceBlock22RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry84.2)) && ((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry85.2))) && (((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry93.2)) && ((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry103.2)))) = true := by decide +kernel

theorem case7SourceBlock22RowsPart4Item0 : case7RowOk ((22,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock22KeysPart4Item0 : decide (((22,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock22RowsPart4Item1 : case7RowOk ((22,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock22KeysPart4Item1 : decide (((22,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock22RowsPart4Item2 : case7RowOk ((22,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock22KeysPart4Item2 : decide (((22,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock22RowsPart4Item3 : case7RowOk ((22,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock22KeysPart4Item3 : decide (((22,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock22RowsPart4 : case7RowsForBlock22Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock22Part4, List.all_cons, List.all_nil, case7SourceBlock22RowsPart4Item0, case7SourceBlock22RowsPart4Item1, case7SourceBlock22RowsPart4Item2, case7SourceBlock22RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock22KeysPart4 :
    case7RowsForBlock22Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock22KeysPart4Item0 (case7BoolAndTrue case7SourceBlock22KeysPart4Item1 (case7BoolAndTrue case7SourceBlock22KeysPart4Item2 (case7BoolAndTrue case7SourceBlock22KeysPart4Item3 rfl))))

theorem case7SourceBlock22RowsPart5Item0 : case7RowOk ((22,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock22KeysPart5Item0 : decide (((22,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock22RowsPart5Item1 : case7RowOk ((22,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock22KeysPart5Item1 : decide (((22,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock22RowsPart5Item2 : case7RowOk ((22,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock22KeysPart5Item2 : decide (((22,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock22RowsPart5Item3 : case7RowOk ((22,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock22RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock22KeysPart5Item3 : decide (((22,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock22RowsPart5 : case7RowsForBlock22Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock22Part5, List.all_cons, List.all_nil, case7SourceBlock22RowsPart5Item0, case7SourceBlock22RowsPart5Item1, case7SourceBlock22RowsPart5Item2, case7SourceBlock22RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock22KeysPart5 :
    case7RowsForBlock22Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock22KeysPart5Item0 (case7BoolAndTrue case7SourceBlock22KeysPart5Item1 (case7BoolAndTrue case7SourceBlock22KeysPart5Item2 (case7BoolAndTrue case7SourceBlock22KeysPart5Item3 rfl))))

private theorem case7SourceBlock22RowsPart6Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry95.2) && (sparseRow (case7LookupBlock case7BlockCache 22) case7BEntry105.2)) = true := by decide +kernel

theorem case7SourceBlock22RowsPart6Item0 : case7RowOk ((22,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock22RowsPart6Item0_batch).1)
theorem case7SourceBlock22KeysPart6Item0 : decide (((22,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock22RowsPart6Item1 : case7RowOk ((22,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((22,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock22RowsPart6Item0_batch).2)
theorem case7SourceBlock22KeysPart6Item1 : decide (((22,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((22,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock22RowsPart6 : case7RowsForBlock22Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock22Part6, List.all_cons, List.all_nil, case7SourceBlock22RowsPart6Item0, case7SourceBlock22RowsPart6Item1, Bool.true_and]

theorem case7SourceBlock22KeysPart6 :
    case7RowsForBlock22Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((22,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock22KeysPart6Item0 (case7BoolAndTrue case7SourceBlock22KeysPart6Item1 rfl))

theorem case7SourceBlock22Rows :
    case7RangeCheck case7ActualBlockRowsOK 22 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock22.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock22RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock22RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock22RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock22RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock22RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock22RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock22RowsPart0 p hp

theorem case7SourceBlock22Keys :
    case7RangeCheck case7ActualBlockKeysOK 22 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock22.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock22KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock22KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock22KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock22KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock22KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock22KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock22KeysPart0 p hp


theorem case7SourceBlock23Enum :
    case7RangeCheck case7RowBlockCheck 23 1 = true :=
  case7BoundedRows_check 23 (by decide +kernel)

private theorem case7SourceBlock23RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry82.2)))) = true := by decide +kernel

theorem case7SourceBlock23RowsPart0Item0 : case7RowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock23KeysPart0Item0 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock23RowsPart0Item1 : case7RowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock23KeysPart0Item1 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock23RowsPart0Item2 : case7RowOk ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock23KeysPart0Item2 : decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock23RowsPart0Item3 : case7RowOk ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock23KeysPart0Item3 : decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock23RowsPart0 : case7RowsForBlock23Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part0, List.all_cons, List.all_nil, case7SourceBlock23RowsPart0Item0, case7SourceBlock23RowsPart0Item1, case7SourceBlock23RowsPart0Item2, case7SourceBlock23RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart0 :
    case7RowsForBlock23Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart0Item0 (case7BoolAndTrue case7SourceBlock23KeysPart0Item1 (case7BoolAndTrue case7SourceBlock23KeysPart0Item2 (case7BoolAndTrue case7SourceBlock23KeysPart0Item3 rfl))))

theorem case7SourceBlock23RowsPart1Item0 : case7RowOk ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock23KeysPart1Item0 : decide (((23,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock23RowsPart1Item1 : case7RowOk ((23,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock23KeysPart1Item1 : decide (((23,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock23RowsPart1Item2 : case7RowOk ((23,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock23KeysPart1Item2 : decide (((23,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock23RowsPart1Item3 : case7RowOk ((23,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock23KeysPart1Item3 : decide (((23,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock23RowsPart1 : case7RowsForBlock23Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part1, List.all_cons, List.all_nil, case7SourceBlock23RowsPart1Item0, case7SourceBlock23RowsPart1Item1, case7SourceBlock23RowsPart1Item2, case7SourceBlock23RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart1 :
    case7RowsForBlock23Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart1Item0 (case7BoolAndTrue case7SourceBlock23KeysPart1Item1 (case7BoolAndTrue case7SourceBlock23KeysPart1Item2 (case7BoolAndTrue case7SourceBlock23KeysPart1Item3 rfl))))

private theorem case7SourceBlock23RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry88.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry74.2))) && (((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry76.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry83.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry89.2)))) = true := by decide +kernel

theorem case7SourceBlock23RowsPart2Item0 : case7RowOk ((23,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock23KeysPart2Item0 : decide (((23,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock23RowsPart2Item1 : case7RowOk ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock23KeysPart2Item1 : decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock23RowsPart2Item2 : case7RowOk ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock23KeysPart2Item2 : decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock23RowsPart2Item3 : case7RowOk ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock23KeysPart2Item3 : decide (((23,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock23RowsPart2 : case7RowsForBlock23Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part2, List.all_cons, List.all_nil, case7SourceBlock23RowsPart2Item0, case7SourceBlock23RowsPart2Item1, case7SourceBlock23RowsPart2Item2, case7SourceBlock23RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart2 :
    case7RowsForBlock23Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart2Item0 (case7BoolAndTrue case7SourceBlock23KeysPart2Item1 (case7BoolAndTrue case7SourceBlock23KeysPart2Item2 (case7BoolAndTrue case7SourceBlock23KeysPart2Item3 rfl))))

theorem case7SourceBlock23RowsPart3Item0 : case7RowOk ((23,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock23KeysPart3Item0 : decide (((23,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock23RowsPart3Item1 : case7RowOk ((23,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock23KeysPart3Item1 : decide (((23,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock23RowsPart3Item2 : case7RowOk ((23,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock23KeysPart3Item2 : decide (((23,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock23RowsPart3Item3 : case7RowOk ((23,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock23KeysPart3Item3 : decide (((23,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock23RowsPart3 : case7RowsForBlock23Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part3, List.all_cons, List.all_nil, case7SourceBlock23RowsPart3Item0, case7SourceBlock23RowsPart3Item1, case7SourceBlock23RowsPart3Item2, case7SourceBlock23RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart3 :
    case7RowsForBlock23Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart3Item0 (case7BoolAndTrue case7SourceBlock23KeysPart3Item1 (case7BoolAndTrue case7SourceBlock23KeysPart3Item2 (case7BoolAndTrue case7SourceBlock23KeysPart3Item3 rfl))))

private theorem case7SourceBlock23RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry78.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry84.2))) && (((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry90.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry80.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry85.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry91.2)))) = true := by decide +kernel

theorem case7SourceBlock23RowsPart4Item0 : case7RowOk ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock23KeysPart4Item0 : decide (((23,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock23RowsPart4Item1 : case7RowOk ((23,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock23KeysPart4Item1 : decide (((23,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock23RowsPart4Item2 : case7RowOk ((23,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock23KeysPart4Item2 : decide (((23,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock23RowsPart4Item3 : case7RowOk ((23,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock23KeysPart4Item3 : decide (((23,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock23RowsPart4 : case7RowsForBlock23Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part4, List.all_cons, List.all_nil, case7SourceBlock23RowsPart4Item0, case7SourceBlock23RowsPart4Item1, case7SourceBlock23RowsPart4Item2, case7SourceBlock23RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart4 :
    case7RowsForBlock23Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart4Item0 (case7BoolAndTrue case7SourceBlock23KeysPart4Item1 (case7BoolAndTrue case7SourceBlock23KeysPart4Item2 (case7BoolAndTrue case7SourceBlock23KeysPart4Item3 rfl))))

theorem case7SourceBlock23RowsPart5Item0 : case7RowOk ((23,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock23KeysPart5Item0 : decide (((23,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock23RowsPart5Item1 : case7RowOk ((23,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock23KeysPart5Item1 : decide (((23,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock23RowsPart5Item2 : case7RowOk ((23,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock23KeysPart5Item2 : decide (((23,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock23RowsPart5Item3 : case7RowOk ((23,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock23KeysPart5Item3 : decide (((23,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock23RowsPart5 : case7RowsForBlock23Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part5, List.all_cons, List.all_nil, case7SourceBlock23RowsPart5Item0, case7SourceBlock23RowsPart5Item1, case7SourceBlock23RowsPart5Item2, case7SourceBlock23RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart5 :
    case7RowsForBlock23Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart5Item0 (case7BoolAndTrue case7SourceBlock23KeysPart5Item1 (case7BoolAndTrue case7SourceBlock23KeysPart5Item2 (case7BoolAndTrue case7SourceBlock23KeysPart5Item3 rfl))))

private theorem case7SourceBlock23RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry92.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry86.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry93.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry94.2))) && (((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry103.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry104.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry116.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry95.2)))) = true := by decide +kernel

theorem case7SourceBlock23RowsPart6Item0 : case7RowOk ((23,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock23KeysPart6Item0 : decide (((23,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock23RowsPart6Item1 : case7RowOk ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock23KeysPart6Item1 : decide (((23,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock23RowsPart6Item2 : case7RowOk ((23,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock23KeysPart6Item2 : decide (((23,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock23RowsPart6Item3 : case7RowOk ((23,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock23KeysPart6Item3 : decide (((23,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock23RowsPart6 : case7RowsForBlock23Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part6, List.all_cons, List.all_nil, case7SourceBlock23RowsPart6Item0, case7SourceBlock23RowsPart6Item1, case7SourceBlock23RowsPart6Item2, case7SourceBlock23RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart6 :
    case7RowsForBlock23Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart6Item0 (case7BoolAndTrue case7SourceBlock23KeysPart6Item1 (case7BoolAndTrue case7SourceBlock23KeysPart6Item2 (case7BoolAndTrue case7SourceBlock23KeysPart6Item3 rfl))))

theorem case7SourceBlock23RowsPart7Item0 : case7RowOk ((23,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock23KeysPart7Item0 : decide (((23,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock23RowsPart7Item1 : case7RowOk ((23,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock23KeysPart7Item1 : decide (((23,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104 (by decide))

theorem case7SourceBlock23RowsPart7Item2 : case7RowOk ((23,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock23KeysPart7Item2 : decide (((23,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116 (by decide))

theorem case7SourceBlock23RowsPart7Item3 : case7RowOk ((23,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock23KeysPart7Item3 : decide (((23,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock23RowsPart7 : case7RowsForBlock23Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part7, List.all_cons, List.all_nil, case7SourceBlock23RowsPart7Item0, case7SourceBlock23RowsPart7Item1, case7SourceBlock23RowsPart7Item2, case7SourceBlock23RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart7 :
    case7RowsForBlock23Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart7Item0 (case7BoolAndTrue case7SourceBlock23KeysPart7Item1 (case7BoolAndTrue case7SourceBlock23KeysPart7Item2 (case7BoolAndTrue case7SourceBlock23KeysPart7Item3 rfl))))

private theorem case7SourceBlock23RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry105.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry106.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry118.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry107.2))) && (((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry120.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry123.2)) && ((sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry124.2) && (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry125.2)))) = true := by decide +kernel

theorem case7SourceBlock23RowsPart8Item0 : case7RowOk ((23,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock23KeysPart8Item0 : decide (((23,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock23RowsPart8Item1 : case7RowOk ((23,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock23KeysPart8Item1 : decide (((23,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106 (by decide))

theorem case7SourceBlock23RowsPart8Item2 : case7RowOk ((23,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock23KeysPart8Item2 : decide (((23,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118 (by decide))

theorem case7SourceBlock23RowsPart8Item3 : case7RowOk ((23,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock23KeysPart8Item3 : decide (((23,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107 (by decide))

theorem case7SourceBlock23RowsPart8 : case7RowsForBlock23Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part8, List.all_cons, List.all_nil, case7SourceBlock23RowsPart8Item0, case7SourceBlock23RowsPart8Item1, case7SourceBlock23RowsPart8Item2, case7SourceBlock23RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart8 :
    case7RowsForBlock23Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart8Item0 (case7BoolAndTrue case7SourceBlock23KeysPart8Item1 (case7BoolAndTrue case7SourceBlock23KeysPart8Item2 (case7BoolAndTrue case7SourceBlock23KeysPart8Item3 rfl))))

theorem case7SourceBlock23RowsPart9Item0 : case7RowOk ((23,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock23KeysPart9Item0 : decide (((23,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120 (by decide))

theorem case7SourceBlock23RowsPart9Item1 : case7RowOk ((23,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock23KeysPart9Item1 : decide (((23,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock23RowsPart9Item2 : case7RowOk ((23,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock23KeysPart9Item2 : decide (((23,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124 (by decide))

theorem case7SourceBlock23RowsPart9Item3 : case7RowOk ((23,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock23RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock23KeysPart9Item3 : decide (((23,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125 (by decide))

theorem case7SourceBlock23RowsPart9 : case7RowsForBlock23Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part9, List.all_cons, List.all_nil, case7SourceBlock23RowsPart9Item0, case7SourceBlock23RowsPart9Item1, case7SourceBlock23RowsPart9Item2, case7SourceBlock23RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock23KeysPart9 :
    case7RowsForBlock23Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((23,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart9Item0 (case7BoolAndTrue case7SourceBlock23KeysPart9Item1 (case7BoolAndTrue case7SourceBlock23KeysPart9Item2 (case7BoolAndTrue case7SourceBlock23KeysPart9Item3 rfl))))

private theorem case7SourceBlock23RowsPart10Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 23) case7BEntry126.2) = true := by decide +kernel

theorem case7SourceBlock23RowsPart10Item0 : case7RowOk ((23,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((23,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126
    (by decide) (sparseRow_zero case7SourceBlock23RowsPart10Item0_batch)
theorem case7SourceBlock23KeysPart10Item0 : decide (((23,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((23,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126 (by decide))

theorem case7SourceBlock23RowsPart10 : case7RowsForBlock23Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock23Part10, List.all_cons, List.all_nil, case7SourceBlock23RowsPart10Item0, Bool.true_and]

theorem case7SourceBlock23KeysPart10 :
    case7RowsForBlock23Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock23KeysPart10Item0 rfl)

theorem case7SourceBlock23Rows :
    case7RangeCheck case7ActualBlockRowsOK 23 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock23.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock23RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock23RowsPart0 p hp

theorem case7SourceBlock23Keys :
    case7RangeCheck case7ActualBlockKeysOK 23 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock23.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock23KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock23KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
