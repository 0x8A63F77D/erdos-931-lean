module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock29Enum :
    case7RangeCheck case7RowBlockCheck 29 1 = true :=
  case7BoundedRows_check 29 (by decide +kernel)

private theorem case7SourceBlock29RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry82.2)))) = true := by decide +kernel

theorem case7SourceBlock29RowsPart0Item0 : case7RowOk ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock29KeysPart0Item0 : decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock29RowsPart0Item1 : case7RowOk ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock29KeysPart0Item1 : decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock29RowsPart0Item2 : case7RowOk ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock29KeysPart0Item2 : decide (((29,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock29RowsPart0Item3 : case7RowOk ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock29KeysPart0Item3 : decide (((29,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock29RowsPart0 : case7RowsForBlock29Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part0, List.all_cons, List.all_nil, case7SourceBlock29RowsPart0Item0, case7SourceBlock29RowsPart0Item1, case7SourceBlock29RowsPart0Item2, case7SourceBlock29RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock29KeysPart0 :
    case7RowsForBlock29Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart0Item0 (case7BoolAndTrue case7SourceBlock29KeysPart0Item1 (case7BoolAndTrue case7SourceBlock29KeysPart0Item2 (case7BoolAndTrue case7SourceBlock29KeysPart0Item3 rfl))))

theorem case7SourceBlock29RowsPart1Item0 : case7RowOk ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock29KeysPart1Item0 : decide (((29,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock29RowsPart1Item1 : case7RowOk ((29,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock29KeysPart1Item1 : decide (((29,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock29RowsPart1Item2 : case7RowOk ((29,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock29KeysPart1Item2 : decide (((29,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock29RowsPart1Item3 : case7RowOk ((29,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock29KeysPart1Item3 : decide (((29,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock29RowsPart1 : case7RowsForBlock29Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part1, List.all_cons, List.all_nil, case7SourceBlock29RowsPart1Item0, case7SourceBlock29RowsPart1Item1, case7SourceBlock29RowsPart1Item2, case7SourceBlock29RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock29KeysPart1 :
    case7RowsForBlock29Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart1Item0 (case7BoolAndTrue case7SourceBlock29KeysPart1Item1 (case7BoolAndTrue case7SourceBlock29KeysPart1Item2 (case7BoolAndTrue case7SourceBlock29KeysPart1Item3 rfl))))

private theorem case7SourceBlock29RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry73.2)) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry75.2))) && (((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry83.2)) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry78.2)))) = true := by decide +kernel

theorem case7SourceBlock29RowsPart2Item0 : case7RowOk ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock29KeysPart2Item0 : decide (((29,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock29RowsPart2Item1 : case7RowOk ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock29KeysPart2Item1 : decide (((29,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock29RowsPart2Item2 : case7RowOk ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock29KeysPart2Item2 : decide (((29,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock29RowsPart2Item3 : case7RowOk ((29,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock29KeysPart2Item3 : decide (((29,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock29RowsPart2 : case7RowsForBlock29Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part2, List.all_cons, List.all_nil, case7SourceBlock29RowsPart2Item0, case7SourceBlock29RowsPart2Item1, case7SourceBlock29RowsPart2Item2, case7SourceBlock29RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock29KeysPart2 :
    case7RowsForBlock29Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart2Item0 (case7BoolAndTrue case7SourceBlock29KeysPart2Item1 (case7BoolAndTrue case7SourceBlock29KeysPart2Item2 (case7BoolAndTrue case7SourceBlock29KeysPart2Item3 rfl))))

theorem case7SourceBlock29RowsPart3Item0 : case7RowOk ((29,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock29KeysPart3Item0 : decide (((29,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock29RowsPart3Item1 : case7RowOk ((29,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock29KeysPart3Item1 : decide (((29,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock29RowsPart3Item2 : case7RowOk ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock29KeysPart3Item2 : decide (((29,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock29RowsPart3Item3 : case7RowOk ((29,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock29KeysPart3Item3 : decide (((29,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock29RowsPart3 : case7RowsForBlock29Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part3, List.all_cons, List.all_nil, case7SourceBlock29RowsPart3Item0, case7SourceBlock29RowsPart3Item1, case7SourceBlock29RowsPart3Item2, case7SourceBlock29RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock29KeysPart3 :
    case7RowsForBlock29Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart3Item0 (case7BoolAndTrue case7SourceBlock29KeysPart3Item1 (case7BoolAndTrue case7SourceBlock29KeysPart3Item2 (case7BoolAndTrue case7SourceBlock29KeysPart3Item3 rfl))))

private theorem case7SourceBlock29RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry84.2)) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry85.2))) && (((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry93.2)) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry103.2)))) = true := by decide +kernel

theorem case7SourceBlock29RowsPart4Item0 : case7RowOk ((29,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock29KeysPart4Item0 : decide (((29,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock29RowsPart4Item1 : case7RowOk ((29,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock29KeysPart4Item1 : decide (((29,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock29RowsPart4Item2 : case7RowOk ((29,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock29KeysPart4Item2 : decide (((29,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock29RowsPart4Item3 : case7RowOk ((29,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock29KeysPart4Item3 : decide (((29,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock29RowsPart4 : case7RowsForBlock29Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part4, List.all_cons, List.all_nil, case7SourceBlock29RowsPart4Item0, case7SourceBlock29RowsPart4Item1, case7SourceBlock29RowsPart4Item2, case7SourceBlock29RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock29KeysPart4 :
    case7RowsForBlock29Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart4Item0 (case7BoolAndTrue case7SourceBlock29KeysPart4Item1 (case7BoolAndTrue case7SourceBlock29KeysPart4Item2 (case7BoolAndTrue case7SourceBlock29KeysPart4Item3 rfl))))

theorem case7SourceBlock29RowsPart5Item0 : case7RowOk ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock29KeysPart5Item0 : decide (((29,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock29RowsPart5Item1 : case7RowOk ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock29KeysPart5Item1 : decide (((29,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock29RowsPart5Item2 : case7RowOk ((29,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock29KeysPart5Item2 : decide (((29,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock29RowsPart5Item3 : case7RowOk ((29,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock29KeysPart5Item3 : decide (((29,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock29RowsPart5 : case7RowsForBlock29Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part5, List.all_cons, List.all_nil, case7SourceBlock29RowsPart5Item0, case7SourceBlock29RowsPart5Item1, case7SourceBlock29RowsPart5Item2, case7SourceBlock29RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock29KeysPart5 :
    case7RowsForBlock29Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart5Item0 (case7BoolAndTrue case7SourceBlock29KeysPart5Item1 (case7BoolAndTrue case7SourceBlock29KeysPart5Item2 (case7BoolAndTrue case7SourceBlock29KeysPart5Item3 rfl))))

private theorem case7SourceBlock29RowsPart6Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry104.2) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry95.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry105.2))) && (((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry106.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry107.2)) && ((sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry123.2) && (sparseRow (case7LookupBlock case7BlockCache 29) case7BEntry124.2)))) = true := by decide +kernel

theorem case7SourceBlock29RowsPart6Item0 : case7RowOk ((29,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart6Item0_batch).1).1)
theorem case7SourceBlock29KeysPart6Item0 : decide (((29,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104 (by decide))

theorem case7SourceBlock29RowsPart6Item1 : case7RowOk ((29,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock29KeysPart6Item1 : decide (((29,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock29RowsPart6Item2 : case7RowOk ((29,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock29KeysPart6Item2 : decide (((29,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock29RowsPart6Item3 : case7RowOk ((29,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock29KeysPart6Item3 : decide (((29,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106 (by decide))

theorem case7SourceBlock29RowsPart6 : case7RowsForBlock29Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part6, List.all_cons, List.all_nil, case7SourceBlock29RowsPart6Item0, case7SourceBlock29RowsPart6Item1, case7SourceBlock29RowsPart6Item2, case7SourceBlock29RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock29KeysPart6 :
    case7RowsForBlock29Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart6Item0 (case7BoolAndTrue case7SourceBlock29KeysPart6Item1 (case7BoolAndTrue case7SourceBlock29KeysPart6Item2 (case7BoolAndTrue case7SourceBlock29KeysPart6Item3 rfl))))

theorem case7SourceBlock29RowsPart7Item0 : case7RowOk ((29,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock29KeysPart7Item0 : decide (((29,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107 (by decide))

theorem case7SourceBlock29RowsPart7Item1 : case7RowOk ((29,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock29KeysPart7Item1 : decide (((29,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock29RowsPart7Item2 : case7RowOk ((29,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((29,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock29RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock29KeysPart7Item2 : decide (((29,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((29,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124 (by decide))

theorem case7SourceBlock29RowsPart7 : case7RowsForBlock29Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock29Part7, List.all_cons, List.all_nil, case7SourceBlock29RowsPart7Item0, case7SourceBlock29RowsPart7Item1, case7SourceBlock29RowsPart7Item2, Bool.true_and]

theorem case7SourceBlock29KeysPart7 :
    case7RowsForBlock29Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((29,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock29KeysPart7Item0 (case7BoolAndTrue case7SourceBlock29KeysPart7Item1 (case7BoolAndTrue case7SourceBlock29KeysPart7Item2 rfl)))

theorem case7SourceBlock29Rows :
    case7RangeCheck case7ActualBlockRowsOK 29 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock29.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock29RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock29RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock29RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock29RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock29RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock29RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock29RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock29RowsPart0 p hp

theorem case7SourceBlock29Keys :
    case7RangeCheck case7ActualBlockKeysOK 29 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock29.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock29KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock29KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock29KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock29KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock29KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock29KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock29KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock29KeysPart0 p hp


theorem case7SourceBlock30Enum :
    case7RangeCheck case7RowBlockCheck 30 1 = true :=
  case7BoundedRows_check 30 (by decide +kernel)

private theorem case7SourceBlock30RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry12.2)))) = true := by decide +kernel

theorem case7SourceBlock30RowsPart0Item0 : case7RowOk ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock30KeysPart0Item0 : decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock30RowsPart0Item1 : case7RowOk ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock30KeysPart0Item1 : decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock30RowsPart0Item2 : case7RowOk ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock30KeysPart0Item2 : decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock30RowsPart0Item3 : case7RowOk ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock30KeysPart0Item3 : decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock30RowsPart0 : case7RowsForBlock30Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock30Part0, List.all_cons, List.all_nil, case7SourceBlock30RowsPart0Item0, case7SourceBlock30RowsPart0Item1, case7SourceBlock30RowsPart0Item2, case7SourceBlock30RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock30KeysPart0 :
    case7RowsForBlock30Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock30KeysPart0Item0 (case7BoolAndTrue case7SourceBlock30KeysPart0Item1 (case7BoolAndTrue case7SourceBlock30KeysPart0Item2 (case7BoolAndTrue case7SourceBlock30KeysPart0Item3 rfl))))

theorem case7SourceBlock30RowsPart1Item0 : case7RowOk ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock30KeysPart1Item0 : decide (((30,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock30RowsPart1Item1 : case7RowOk ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock30KeysPart1Item1 : decide (((30,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock30RowsPart1Item2 : case7RowOk ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock30KeysPart1Item2 : decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock30RowsPart1Item3 : case7RowOk ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock30KeysPart1Item3 : decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock30RowsPart1 : case7RowsForBlock30Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock30Part1, List.all_cons, List.all_nil, case7SourceBlock30RowsPart1Item0, case7SourceBlock30RowsPart1Item1, case7SourceBlock30RowsPart1Item2, case7SourceBlock30RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock30KeysPart1 :
    case7RowsForBlock30Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock30KeysPart1Item0 (case7BoolAndTrue case7SourceBlock30KeysPart1Item1 (case7BoolAndTrue case7SourceBlock30KeysPart1Item2 (case7BoolAndTrue case7SourceBlock30KeysPart1Item3 rfl))))

private theorem case7SourceBlock30RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry13.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry14.2)) && ((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry21.2))) && (((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry37.2)) && ((sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 30) case7BEntry66.2)))) = true := by decide +kernel

theorem case7SourceBlock30RowsPart2Item0 : case7RowOk ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock30KeysPart2Item0 : decide (((30,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock30RowsPart2Item1 : case7RowOk ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock30KeysPart2Item1 : decide (((30,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock30RowsPart2Item2 : case7RowOk ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock30KeysPart2Item2 : decide (((30,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock30RowsPart2Item3 : case7RowOk ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock30KeysPart2Item3 : decide (((30,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock30RowsPart2 : case7RowsForBlock30Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock30Part2, List.all_cons, List.all_nil, case7SourceBlock30RowsPart2Item0, case7SourceBlock30RowsPart2Item1, case7SourceBlock30RowsPart2Item2, case7SourceBlock30RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock30KeysPart2 :
    case7RowsForBlock30Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock30KeysPart2Item0 (case7BoolAndTrue case7SourceBlock30KeysPart2Item1 (case7BoolAndTrue case7SourceBlock30KeysPart2Item2 (case7BoolAndTrue case7SourceBlock30KeysPart2Item3 rfl))))

theorem case7SourceBlock30RowsPart3Item0 : case7RowOk ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock30KeysPart3Item0 : decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock30RowsPart3Item1 : case7RowOk ((30,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock30KeysPart3Item1 : decide (((30,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock30RowsPart3Item2 : case7RowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock30KeysPart3Item2 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock30RowsPart3Item3 : case7RowOk ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock30RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock30KeysPart3Item3 : decide (((30,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock30RowsPart3 : case7RowsForBlock30Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock30Part3, List.all_cons, List.all_nil, case7SourceBlock30RowsPart3Item0, case7SourceBlock30RowsPart3Item1, case7SourceBlock30RowsPart3Item2, case7SourceBlock30RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock30KeysPart3 :
    case7RowsForBlock30Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((30,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock30KeysPart3Item0 (case7BoolAndTrue case7SourceBlock30KeysPart3Item1 (case7BoolAndTrue case7SourceBlock30KeysPart3Item2 (case7BoolAndTrue case7SourceBlock30KeysPart3Item3 rfl))))

theorem case7SourceBlock30Rows :
    case7RangeCheck case7ActualBlockRowsOK 30 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock30.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock30RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock30RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock30RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock30RowsPart0 p hp

theorem case7SourceBlock30Keys :
    case7RangeCheck case7ActualBlockKeysOK 30 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock30.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock30KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock30KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock30KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock30KeysPart0 p hp


theorem case7SourceBlock31Enum :
    case7RangeCheck case7RowBlockCheck 31 1 = true :=
  case7BoundedRows_check 31 (by decide +kernel)

private theorem case7SourceBlock31RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry12.2)) && ((sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry66.2)))) = true := by decide +kernel

theorem case7SourceBlock31RowsPart0Item0 : case7RowOk ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock31KeysPart0Item0 : decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock31RowsPart0Item1 : case7RowOk ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock31KeysPart0Item1 : decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock31RowsPart0Item2 : case7RowOk ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock31KeysPart0Item2 : decide (((31,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock31RowsPart0Item3 : case7RowOk ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock31KeysPart0Item3 : decide (((31,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock31RowsPart0 : case7RowsForBlock31Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock31Part0, List.all_cons, List.all_nil, case7SourceBlock31RowsPart0Item0, case7SourceBlock31RowsPart0Item1, case7SourceBlock31RowsPart0Item2, case7SourceBlock31RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock31KeysPart0 :
    case7RowsForBlock31Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock31KeysPart0Item0 (case7BoolAndTrue case7SourceBlock31KeysPart0Item1 (case7BoolAndTrue case7SourceBlock31KeysPart0Item2 (case7BoolAndTrue case7SourceBlock31KeysPart0Item3 rfl))))

theorem case7SourceBlock31RowsPart1Item0 : case7RowOk ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock31KeysPart1Item0 : decide (((31,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock31RowsPart1Item1 : case7RowOk ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock31KeysPart1Item1 : decide (((31,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock31RowsPart1Item2 : case7RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock31KeysPart1Item2 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock31RowsPart1Item3 : case7RowOk ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock31RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock31KeysPart1Item3 : decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock31RowsPart1 : case7RowsForBlock31Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock31Part1, List.all_cons, List.all_nil, case7SourceBlock31RowsPart1Item0, case7SourceBlock31RowsPart1Item1, case7SourceBlock31RowsPart1Item2, case7SourceBlock31RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock31KeysPart1 :
    case7RowsForBlock31Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock31KeysPart1Item0 (case7BoolAndTrue case7SourceBlock31KeysPart1Item1 (case7BoolAndTrue case7SourceBlock31KeysPart1Item2 (case7BoolAndTrue case7SourceBlock31KeysPart1Item3 rfl))))

private theorem case7SourceBlock31RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 31) case7BEntry72.2)) = true := by decide +kernel

theorem case7SourceBlock31RowsPart2Item0 : case7RowOk ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock31RowsPart2Item0_batch).1)
theorem case7SourceBlock31KeysPart2Item0 : decide (((31,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock31RowsPart2Item1 : case7RowOk ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock31RowsPart2Item0_batch).2)
theorem case7SourceBlock31KeysPart2Item1 : decide (((31,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock31RowsPart2 : case7RowsForBlock31Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock31Part2, List.all_cons, List.all_nil, case7SourceBlock31RowsPart2Item0, case7SourceBlock31RowsPart2Item1, Bool.true_and]

theorem case7SourceBlock31KeysPart2 :
    case7RowsForBlock31Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock31KeysPart2Item0 (case7BoolAndTrue case7SourceBlock31KeysPart2Item1 rfl))

theorem case7SourceBlock31Rows :
    case7RangeCheck case7ActualBlockRowsOK 31 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock31.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock31 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock31RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock31RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock31RowsPart0 p hp

theorem case7SourceBlock31Keys :
    case7RangeCheck case7ActualBlockKeysOK 31 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock31.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock31 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock31KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock31KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock31KeysPart0 p hp


theorem case7SourceBlock32Enum :
    case7RangeCheck case7RowBlockCheck 32 1 = true :=
  case7BoundedRows_check 32 (by decide +kernel)

private theorem case7SourceBlock32RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry66.2))) && (((sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry68.2)) && ((sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 32) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock32RowsPart0Item0 : case7RowOk ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock32KeysPart0Item0 : decide (((32,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock32RowsPart0Item1 : case7RowOk ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock32KeysPart0Item1 : decide (((32,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock32RowsPart0Item2 : case7RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock32KeysPart0Item2 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock32RowsPart0Item3 : case7RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock32KeysPart0Item3 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock32RowsPart0 : case7RowsForBlock32Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock32Part0, List.all_cons, List.all_nil, case7SourceBlock32RowsPart0Item0, case7SourceBlock32RowsPart0Item1, case7SourceBlock32RowsPart0Item2, case7SourceBlock32RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock32KeysPart0 :
    case7RowsForBlock32Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((32,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock32KeysPart0Item0 (case7BoolAndTrue case7SourceBlock32KeysPart0Item1 (case7BoolAndTrue case7SourceBlock32KeysPart0Item2 (case7BoolAndTrue case7SourceBlock32KeysPart0Item3 rfl))))

theorem case7SourceBlock32RowsPart1Item0 : case7RowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock32KeysPart1Item0 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock32RowsPart1Item1 : case7RowOk ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock32KeysPart1Item1 : decide (((32,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock32RowsPart1Item2 : case7RowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock32KeysPart1Item2 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock32RowsPart1Item3 : case7RowOk ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock32RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock32KeysPart1Item3 : decide (((32,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock32RowsPart1 : case7RowsForBlock32Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock32Part1, List.all_cons, List.all_nil, case7SourceBlock32RowsPart1Item0, case7SourceBlock32RowsPart1Item1, case7SourceBlock32RowsPart1Item2, case7SourceBlock32RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock32KeysPart1 :
    case7RowsForBlock32Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock32KeysPart1Item0 (case7BoolAndTrue case7SourceBlock32KeysPart1Item1 (case7BoolAndTrue case7SourceBlock32KeysPart1Item2 (case7BoolAndTrue case7SourceBlock32KeysPart1Item3 rfl))))

theorem case7SourceBlock32Rows :
    case7RangeCheck case7ActualBlockRowsOK 32 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock32.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock32 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock32RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock32RowsPart0 p hp

theorem case7SourceBlock32Keys :
    case7RangeCheck case7ActualBlockKeysOK 32 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock32.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock32 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock32KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock32KeysPart0 p hp


theorem case7SourceBlock33Enum :
    case7RangeCheck case7RowBlockCheck 33 1 = true :=
  case7BoundedRows_check 33 (by decide +kernel)

private theorem case7SourceBlock33RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry74.2)))) = true := by decide +kernel

theorem case7SourceBlock33RowsPart0Item0 : case7RowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock33KeysPart0Item0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock33RowsPart0Item1 : case7RowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock33KeysPart0Item1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock33RowsPart0Item2 : case7RowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock33KeysPart0Item2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock33RowsPart0Item3 : case7RowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock33KeysPart0Item3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock33RowsPart0 : case7RowsForBlock33Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock33Part0, List.all_cons, List.all_nil, case7SourceBlock33RowsPart0Item0, case7SourceBlock33RowsPart0Item1, case7SourceBlock33RowsPart0Item2, case7SourceBlock33RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock33KeysPart0 :
    case7RowsForBlock33Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock33KeysPart0Item0 (case7BoolAndTrue case7SourceBlock33KeysPart0Item1 (case7BoolAndTrue case7SourceBlock33KeysPart0Item2 (case7BoolAndTrue case7SourceBlock33KeysPart0Item3 rfl))))

theorem case7SourceBlock33RowsPart1Item0 : case7RowOk ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock33KeysPart1Item0 : decide (((33,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock33RowsPart1Item1 : case7RowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock33KeysPart1Item1 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock33RowsPart1Item2 : case7RowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock33KeysPart1Item2 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock33RowsPart1Item3 : case7RowOk ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock33RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock33KeysPart1Item3 : decide (((33,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock33RowsPart1 : case7RowsForBlock33Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock33Part1, List.all_cons, List.all_nil, case7SourceBlock33RowsPart1Item0, case7SourceBlock33RowsPart1Item1, case7SourceBlock33RowsPart1Item2, case7SourceBlock33RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock33KeysPart1 :
    case7RowsForBlock33Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock33KeysPart1Item0 (case7BoolAndTrue case7SourceBlock33KeysPart1Item1 (case7BoolAndTrue case7SourceBlock33KeysPart1Item2 (case7BoolAndTrue case7SourceBlock33KeysPart1Item3 rfl))))

private theorem case7SourceBlock33RowsPart2Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 33) case7BEntry77.2) = true := by decide +kernel

theorem case7SourceBlock33RowsPart2Item0 : case7RowOk ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero case7SourceBlock33RowsPart2Item0_batch)
theorem case7SourceBlock33KeysPart2Item0 : decide (((33,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock33RowsPart2 : case7RowsForBlock33Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock33Part2, List.all_cons, List.all_nil, case7SourceBlock33RowsPart2Item0, Bool.true_and]

theorem case7SourceBlock33KeysPart2 :
    case7RowsForBlock33Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock33KeysPart2Item0 rfl)

theorem case7SourceBlock33Rows :
    case7RangeCheck case7ActualBlockRowsOK 33 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock33.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock33 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock33RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock33RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock33RowsPart0 p hp

theorem case7SourceBlock33Keys :
    case7RangeCheck case7ActualBlockKeysOK 33 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock33.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock33 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock33KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock33KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock33KeysPart0 p hp


theorem case7SourceBlock34Enum :
    case7RangeCheck case7RowBlockCheck 34 1 = true :=
  case7BoundedRows_check 34 (by decide +kernel)

private theorem case7SourceBlock34RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock34RowsPart0Item0 : case7RowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock34KeysPart0Item0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock34RowsPart0Item1 : case7RowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock34KeysPart0Item1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock34RowsPart0Item2 : case7RowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock34KeysPart0Item2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock34RowsPart0Item3 : case7RowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock34KeysPart0Item3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock34RowsPart0 : case7RowsForBlock34Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock34Part0, List.all_cons, List.all_nil, case7SourceBlock34RowsPart0Item0, case7SourceBlock34RowsPart0Item1, case7SourceBlock34RowsPart0Item2, case7SourceBlock34RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock34KeysPart0 :
    case7RowsForBlock34Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock34KeysPart0Item0 (case7BoolAndTrue case7SourceBlock34KeysPart0Item1 (case7BoolAndTrue case7SourceBlock34KeysPart0Item2 (case7BoolAndTrue case7SourceBlock34KeysPart0Item3 rfl))))

theorem case7SourceBlock34RowsPart1Item0 : case7RowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock34KeysPart1Item0 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock34RowsPart1Item1 : case7RowOk ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock34KeysPart1Item1 : decide (((34,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock34RowsPart1Item2 : case7RowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock34KeysPart1Item2 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock34RowsPart1Item3 : case7RowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock34KeysPart1Item3 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock34RowsPart1 : case7RowsForBlock34Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock34Part1, List.all_cons, List.all_nil, case7SourceBlock34RowsPart1Item0, case7SourceBlock34RowsPart1Item1, case7SourceBlock34RowsPart1Item2, case7SourceBlock34RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock34KeysPart1 :
    case7RowsForBlock34Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock34KeysPart1Item0 (case7BoolAndTrue case7SourceBlock34KeysPart1Item1 (case7BoolAndTrue case7SourceBlock34KeysPart1Item2 (case7BoolAndTrue case7SourceBlock34KeysPart1Item3 rfl))))

private theorem case7SourceBlock34RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry74.2) && ((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry77.2))) && ((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry78.2) && ((sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 34) case7BEntry93.2)))) = true := by decide +kernel

theorem case7SourceBlock34RowsPart2Item0 : case7RowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart2Item0_batch).1).1)
theorem case7SourceBlock34KeysPart2Item0 : decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock34RowsPart2Item1 : case7RowOk ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock34KeysPart2Item1 : decide (((34,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock34RowsPart2Item2 : case7RowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock34KeysPart2Item2 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock34RowsPart2Item3 : case7RowOk ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart2Item0_batch).2).1)
theorem case7SourceBlock34KeysPart2Item3 : decide (((34,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock34RowsPart2 : case7RowsForBlock34Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock34Part2, List.all_cons, List.all_nil, case7SourceBlock34RowsPart2Item0, case7SourceBlock34RowsPart2Item1, case7SourceBlock34RowsPart2Item2, case7SourceBlock34RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock34KeysPart2 :
    case7RowsForBlock34Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock34KeysPart2Item0 (case7BoolAndTrue case7SourceBlock34KeysPart2Item1 (case7BoolAndTrue case7SourceBlock34KeysPart2Item2 (case7BoolAndTrue case7SourceBlock34KeysPart2Item3 rfl))))

theorem case7SourceBlock34RowsPart3Item0 : case7RowOk ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock34KeysPart3Item0 : decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock34RowsPart3Item1 : case7RowOk ((34,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((34,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock34RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock34KeysPart3Item1 : decide (((34,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((34,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock34RowsPart3 : case7RowsForBlock34Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock34Part3, List.all_cons, List.all_nil, case7SourceBlock34RowsPart3Item0, case7SourceBlock34RowsPart3Item1, Bool.true_and]

theorem case7SourceBlock34KeysPart3 :
    case7RowsForBlock34Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((34,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock34KeysPart3Item0 (case7BoolAndTrue case7SourceBlock34KeysPart3Item1 rfl))

theorem case7SourceBlock34Rows :
    case7RangeCheck case7ActualBlockRowsOK 34 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock34.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock34RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock34RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock34RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock34RowsPart0 p hp

theorem case7SourceBlock34Keys :
    case7RangeCheck case7ActualBlockKeysOK 34 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock34.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock34KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock34KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock34KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock34KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
