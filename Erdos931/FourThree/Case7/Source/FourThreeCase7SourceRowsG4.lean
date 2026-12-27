module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock5Enum :
    case7RangeCheck case7RowBlockCheck 5 1 = true :=
  case7BoundedRows_check 5 (by decide +kernel)

private theorem case7SourceBlock5RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry65.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry67.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry69.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry70.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry71.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart0Item0 : case7RowOk ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart0Item0 : decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock5RowsPart0Item1 : case7RowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart0Item1 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock5RowsPart0Item2 : case7RowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart0Item2 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock5RowsPart0Item3 : case7RowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart0Item3 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock5RowsPart0 : case7RowsForBlock5Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part0, List.all_cons, List.all_nil, case7SourceBlock5RowsPart0Item0, case7SourceBlock5RowsPart0Item1, case7SourceBlock5RowsPart0Item2, case7SourceBlock5RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart0 :
    case7RowsForBlock5Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart0Item0 (case7BoolAndTrue case7SourceBlock5KeysPart0Item1 (case7BoolAndTrue case7SourceBlock5KeysPart0Item2 (case7BoolAndTrue case7SourceBlock5KeysPart0Item3 rfl))))

theorem case7SourceBlock5RowsPart1Item0 : case7RowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart1Item0 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock5RowsPart1Item1 : case7RowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart1Item1 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock5RowsPart1Item2 : case7RowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart1Item2 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock5RowsPart1Item3 : case7RowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart1Item3 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock5RowsPart1 : case7RowsForBlock5Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part1, List.all_cons, List.all_nil, case7SourceBlock5RowsPart1Item0, case7SourceBlock5RowsPart1Item1, case7SourceBlock5RowsPart1Item2, case7SourceBlock5RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart1 :
    case7RowsForBlock5Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart1Item0 (case7BoolAndTrue case7SourceBlock5KeysPart1Item1 (case7BoolAndTrue case7SourceBlock5KeysPart1Item2 (case7BoolAndTrue case7SourceBlock5KeysPart1Item3 rfl))))

private theorem case7SourceBlock5RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry82.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry88.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry98.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry110.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry130.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry74.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart2Item0 : case7RowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart2Item0 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock5RowsPart2Item1 : case7RowOk ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart2Item1 : decide (((5,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock5RowsPart2Item2 : case7RowOk ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart2Item2 : decide (((5,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98 (by decide))

theorem case7SourceBlock5RowsPart2Item3 : case7RowOk ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry110 case7BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart2Item3 : decide (((5,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry110 case7BEntryMem110 (by decide))

theorem case7SourceBlock5RowsPart2 : case7RowsForBlock5Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part2, List.all_cons, List.all_nil, case7SourceBlock5RowsPart2Item0, case7SourceBlock5RowsPart2Item1, case7SourceBlock5RowsPart2Item2, case7SourceBlock5RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart2 :
    case7RowsForBlock5Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart2Item0 (case7BoolAndTrue case7SourceBlock5KeysPart2Item1 (case7BoolAndTrue case7SourceBlock5KeysPart2Item2 (case7BoolAndTrue case7SourceBlock5KeysPart2Item3 rfl))))

theorem case7SourceBlock5RowsPart3Item0 : case7RowOk ((5,⟨1,1,1,1,11,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,11,0⟩) : ℕ × Case7RowKey) case7BEntry130 case7BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart3Item0 : decide (((5,⟨1,1,1,1,11,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,11,0⟩) : ℕ × Case7RowKey) case7BEntry130 case7BEntryMem130 (by decide))

theorem case7SourceBlock5RowsPart3Item1 : case7RowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart3Item1 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock5RowsPart3Item2 : case7RowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart3Item2 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock5RowsPart3Item3 : case7RowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart3Item3 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock5RowsPart3 : case7RowsForBlock5Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part3, List.all_cons, List.all_nil, case7SourceBlock5RowsPart3Item0, case7SourceBlock5RowsPart3Item1, case7SourceBlock5RowsPart3Item2, case7SourceBlock5RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart3 :
    case7RowsForBlock5Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,11,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart3Item0 (case7BoolAndTrue case7SourceBlock5KeysPart3Item1 (case7BoolAndTrue case7SourceBlock5KeysPart3Item2 (case7BoolAndTrue case7SourceBlock5KeysPart3Item3 rfl))))

private theorem case7SourceBlock5RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry76.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry83.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry89.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry99.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry111.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry131.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry77.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart4Item0 : case7RowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart4Item0 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock5RowsPart4Item1 : case7RowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart4Item1 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock5RowsPart4Item2 : case7RowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart4Item2 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock5RowsPart4Item3 : case7RowOk ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart4Item3 : decide (((5,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock5RowsPart4 : case7RowsForBlock5Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part4, List.all_cons, List.all_nil, case7SourceBlock5RowsPart4Item0, case7SourceBlock5RowsPart4Item1, case7SourceBlock5RowsPart4Item2, case7SourceBlock5RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart4 :
    case7RowsForBlock5Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart4Item0 (case7BoolAndTrue case7SourceBlock5KeysPart4Item1 (case7BoolAndTrue case7SourceBlock5KeysPart4Item2 (case7BoolAndTrue case7SourceBlock5KeysPart4Item3 rfl))))

theorem case7SourceBlock5RowsPart5Item0 : case7RowOk ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart5Item0 : decide (((5,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99 (by decide))

theorem case7SourceBlock5RowsPart5Item1 : case7RowOk ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry111 case7BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart5Item1 : decide (((5,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry111 case7BEntryMem111 (by decide))

theorem case7SourceBlock5RowsPart5Item2 : case7RowOk ((5,⟨1,1,1,1,9,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,9,1⟩) : ℕ × Case7RowKey) case7BEntry131 case7BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart5Item2 : decide (((5,⟨1,1,1,1,9,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,9,1⟩) : ℕ × Case7RowKey) case7BEntry131 case7BEntryMem131 (by decide))

theorem case7SourceBlock5RowsPart5Item3 : case7RowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart5Item3 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock5RowsPart5 : case7RowsForBlock5Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part5, List.all_cons, List.all_nil, case7SourceBlock5RowsPart5Item0, case7SourceBlock5RowsPart5Item1, case7SourceBlock5RowsPart5Item2, case7SourceBlock5RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart5 :
    case7RowsForBlock5Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,9,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart5Item0 (case7BoolAndTrue case7SourceBlock5KeysPart5Item1 (case7BoolAndTrue case7SourceBlock5KeysPart5Item2 (case7BoolAndTrue case7SourceBlock5KeysPart5Item3 rfl))))

private theorem case7SourceBlock5RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry78.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry79.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry84.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry90.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry100.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry112.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry132.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry80.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart6Item0 : case7RowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart6Item0 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock5RowsPart6Item1 : case7RowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart6Item1 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock5RowsPart6Item2 : case7RowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart6Item2 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock5RowsPart6Item3 : case7RowOk ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart6Item3 : decide (((5,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock5RowsPart6 : case7RowsForBlock5Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part6, List.all_cons, List.all_nil, case7SourceBlock5RowsPart6Item0, case7SourceBlock5RowsPart6Item1, case7SourceBlock5RowsPart6Item2, case7SourceBlock5RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart6 :
    case7RowsForBlock5Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart6Item0 (case7BoolAndTrue case7SourceBlock5KeysPart6Item1 (case7BoolAndTrue case7SourceBlock5KeysPart6Item2 (case7BoolAndTrue case7SourceBlock5KeysPart6Item3 rfl))))

theorem case7SourceBlock5RowsPart7Item0 : case7RowOk ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart7Item0 : decide (((5,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100 (by decide))

theorem case7SourceBlock5RowsPart7Item1 : case7RowOk ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry112 case7BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart7Item1 : decide (((5,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry112 case7BEntryMem112 (by decide))

theorem case7SourceBlock5RowsPart7Item2 : case7RowOk ((5,⟨1,1,1,1,7,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,7,2⟩) : ℕ × Case7RowKey) case7BEntry132 case7BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart7Item2 : decide (((5,⟨1,1,1,1,7,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,7,2⟩) : ℕ × Case7RowKey) case7BEntry132 case7BEntryMem132 (by decide))

theorem case7SourceBlock5RowsPart7Item3 : case7RowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart7Item3 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock5RowsPart7 : case7RowsForBlock5Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part7, List.all_cons, List.all_nil, case7SourceBlock5RowsPart7Item0, case7SourceBlock5RowsPart7Item1, case7SourceBlock5RowsPart7Item2, case7SourceBlock5RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart7 :
    case7RowsForBlock5Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,7,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart7Item0 (case7BoolAndTrue case7SourceBlock5KeysPart7Item1 (case7BoolAndTrue case7SourceBlock5KeysPart7Item2 (case7BoolAndTrue case7SourceBlock5KeysPart7Item3 rfl))))

private theorem case7SourceBlock5RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry85.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry91.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry101.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry113.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry133.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry92.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry102.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry114.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart8Item0 : case7RowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart8Item0 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock5RowsPart8Item1 : case7RowOk ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart8Item1 : decide (((5,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock5RowsPart8Item2 : case7RowOk ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart8Item2 : decide (((5,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101 (by decide))

theorem case7SourceBlock5RowsPart8Item3 : case7RowOk ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry113 case7BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart8Item3 : decide (((5,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry113 case7BEntryMem113 (by decide))

theorem case7SourceBlock5RowsPart8 : case7RowsForBlock5Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part8, List.all_cons, List.all_nil, case7SourceBlock5RowsPart8Item0, case7SourceBlock5RowsPart8Item1, case7SourceBlock5RowsPart8Item2, case7SourceBlock5RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart8 :
    case7RowsForBlock5Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart8Item0 (case7BoolAndTrue case7SourceBlock5KeysPart8Item1 (case7BoolAndTrue case7SourceBlock5KeysPart8Item2 (case7BoolAndTrue case7SourceBlock5KeysPart8Item3 rfl))))

theorem case7SourceBlock5RowsPart9Item0 : case7RowOk ((5,⟨1,1,1,1,5,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,5,3⟩) : ℕ × Case7RowKey) case7BEntry133 case7BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart9Item0 : decide (((5,⟨1,1,1,1,5,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,5,3⟩) : ℕ × Case7RowKey) case7BEntry133 case7BEntryMem133 (by decide))

theorem case7SourceBlock5RowsPart9Item1 : case7RowOk ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart9Item1 : decide (((5,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock5RowsPart9Item2 : case7RowOk ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart9Item2 : decide (((5,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102 (by decide))

theorem case7SourceBlock5RowsPart9Item3 : case7RowOk ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry114 case7BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart9Item3 : decide (((5,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry114 case7BEntryMem114 (by decide))

theorem case7SourceBlock5RowsPart9 : case7RowsForBlock5Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part9, List.all_cons, List.all_nil, case7SourceBlock5RowsPart9Item0, case7SourceBlock5RowsPart9Item1, case7SourceBlock5RowsPart9Item2, case7SourceBlock5RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart9 :
    case7RowsForBlock5Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,5,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart9Item0 (case7BoolAndTrue case7SourceBlock5KeysPart9Item1 (case7BoolAndTrue case7SourceBlock5KeysPart9Item2 (case7BoolAndTrue case7SourceBlock5KeysPart9Item3 rfl))))

private theorem case7SourceBlock5RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry134.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry115.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry135.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry86.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry93.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry94.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry103.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry104.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart10Item0 : case7RowOk ((5,⟨1,1,1,1,3,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,3,4⟩) : ℕ × Case7RowKey) case7BEntry134 case7BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart10Item0 : decide (((5,⟨1,1,1,1,3,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,3,4⟩) : ℕ × Case7RowKey) case7BEntry134 case7BEntryMem134 (by decide))

theorem case7SourceBlock5RowsPart10Item1 : case7RowOk ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry115 case7BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart10Item1 : decide (((5,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry115 case7BEntryMem115 (by decide))

theorem case7SourceBlock5RowsPart10Item2 : case7RowOk ((5,⟨1,1,1,1,1,5⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,1,1,5⟩) : ℕ × Case7RowKey) case7BEntry135 case7BEntryMem135
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart10Item2 : decide (((5,⟨1,1,1,1,1,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,1,1,5⟩) : ℕ × Case7RowKey) case7BEntry135 case7BEntryMem135 (by decide))

theorem case7SourceBlock5RowsPart10Item3 : case7RowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart10Item3 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock5RowsPart10 : case7RowsForBlock5Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part10, List.all_cons, List.all_nil, case7SourceBlock5RowsPart10Item0, case7SourceBlock5RowsPart10Item1, case7SourceBlock5RowsPart10Item2, case7SourceBlock5RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart10 :
    case7RowsForBlock5Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,3,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart10Item0 (case7BoolAndTrue case7SourceBlock5KeysPart10Item1 (case7BoolAndTrue case7SourceBlock5KeysPart10Item2 (case7BoolAndTrue case7SourceBlock5KeysPart10Item3 rfl))))

theorem case7SourceBlock5RowsPart11Item0 : case7RowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart11Item0 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock5RowsPart11Item1 : case7RowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart11Item1 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock5RowsPart11Item2 : case7RowOk ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart11Item2 : decide (((5,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock5RowsPart11Item3 : case7RowOk ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart11Item3 : decide (((5,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104 (by decide))

theorem case7SourceBlock5RowsPart11 : case7RowsForBlock5Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part11, List.all_cons, List.all_nil, case7SourceBlock5RowsPart11Item0, case7SourceBlock5RowsPart11Item1, case7SourceBlock5RowsPart11Item2, case7SourceBlock5RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart11 :
    case7RowsForBlock5Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart11Item0 (case7BoolAndTrue case7SourceBlock5KeysPart11Item1 (case7BoolAndTrue case7SourceBlock5KeysPart11Item2 (case7BoolAndTrue case7SourceBlock5KeysPart11Item3 rfl))))

private theorem case7SourceBlock5RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry116.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry117.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry136.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry137.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry95.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry105.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry106.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry118.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart12Item0 : case7RowOk ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart12Item0 : decide (((5,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116 (by decide))

theorem case7SourceBlock5RowsPart12Item1 : case7RowOk ((5,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart12Item1 : decide (((5,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117 (by decide))

theorem case7SourceBlock5RowsPart12Item2 : case7RowOk ((5,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey) case7BEntry136 case7BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart12Item2 : decide (((5,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey) case7BEntry136 case7BEntryMem136 (by decide))

theorem case7SourceBlock5RowsPart12Item3 : case7RowOk ((5,⟨1,1,1,2,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,8,0⟩) : ℕ × Case7RowKey) case7BEntry137 case7BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart12Item3 : decide (((5,⟨1,1,1,2,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,8,0⟩) : ℕ × Case7RowKey) case7BEntry137 case7BEntryMem137 (by decide))

theorem case7SourceBlock5RowsPart12 : case7RowsForBlock5Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part12, List.all_cons, List.all_nil, case7SourceBlock5RowsPart12Item0, case7SourceBlock5RowsPart12Item1, case7SourceBlock5RowsPart12Item2, case7SourceBlock5RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart12 :
    case7RowsForBlock5Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart12Item0 (case7BoolAndTrue case7SourceBlock5KeysPart12Item1 (case7BoolAndTrue case7SourceBlock5KeysPart12Item2 (case7BoolAndTrue case7SourceBlock5KeysPart12Item3 rfl))))

theorem case7SourceBlock5RowsPart13Item0 : case7RowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart13Item0 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock5RowsPart13Item1 : case7RowOk ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart13Item1 : decide (((5,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock5RowsPart13Item2 : case7RowOk ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart13Item2 : decide (((5,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106 (by decide))

theorem case7SourceBlock5RowsPart13Item3 : case7RowOk ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart13Item3 : decide (((5,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118 (by decide))

theorem case7SourceBlock5RowsPart13 : case7RowsForBlock5Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part13, List.all_cons, List.all_nil, case7SourceBlock5RowsPart13Item0, case7SourceBlock5RowsPart13Item1, case7SourceBlock5RowsPart13Item2, case7SourceBlock5RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart13 :
    case7RowsForBlock5Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart13Item0 (case7BoolAndTrue case7SourceBlock5KeysPart13Item1 (case7BoolAndTrue case7SourceBlock5KeysPart13Item2 (case7BoolAndTrue case7SourceBlock5KeysPart13Item3 rfl))))

private theorem case7SourceBlock5RowsPart14Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry119.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry138.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry139.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry107.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry120.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry121.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry140.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry141.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart14Item0 : case7RowOk ((5,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart14Item0 : decide (((5,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119 (by decide))

theorem case7SourceBlock5RowsPart14Item1 : case7RowOk ((5,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey) case7BEntry138 case7BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart14Item1 : decide (((5,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey) case7BEntry138 case7BEntryMem138 (by decide))

theorem case7SourceBlock5RowsPart14Item2 : case7RowOk ((5,⟨1,1,1,2,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,6,1⟩) : ℕ × Case7RowKey) case7BEntry139 case7BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart14Item2 : decide (((5,⟨1,1,1,2,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,6,1⟩) : ℕ × Case7RowKey) case7BEntry139 case7BEntryMem139 (by decide))

theorem case7SourceBlock5RowsPart14Item3 : case7RowOk ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart14Item3 : decide (((5,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107 (by decide))

theorem case7SourceBlock5RowsPart14 : case7RowsForBlock5Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part14, List.all_cons, List.all_nil, case7SourceBlock5RowsPart14Item0, case7SourceBlock5RowsPart14Item1, case7SourceBlock5RowsPart14Item2, case7SourceBlock5RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart14 :
    case7RowsForBlock5Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart14Item0 (case7BoolAndTrue case7SourceBlock5KeysPart14Item1 (case7BoolAndTrue case7SourceBlock5KeysPart14Item2 (case7BoolAndTrue case7SourceBlock5KeysPart14Item3 rfl))))

theorem case7SourceBlock5RowsPart15Item0 : case7RowOk ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart15Item0 : decide (((5,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120 (by decide))

theorem case7SourceBlock5RowsPart15Item1 : case7RowOk ((5,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart15Item1 : decide (((5,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121 (by decide))

theorem case7SourceBlock5RowsPart15Item2 : case7RowOk ((5,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey) case7BEntry140 case7BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart15Item2 : decide (((5,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey) case7BEntry140 case7BEntryMem140 (by decide))

theorem case7SourceBlock5RowsPart15Item3 : case7RowOk ((5,⟨1,1,1,2,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,4,2⟩) : ℕ × Case7RowKey) case7BEntry141 case7BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart14Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart15Item3 : decide (((5,⟨1,1,1,2,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,4,2⟩) : ℕ × Case7RowKey) case7BEntry141 case7BEntryMem141 (by decide))

theorem case7SourceBlock5RowsPart15 : case7RowsForBlock5Part15.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part15, List.all_cons, List.all_nil, case7SourceBlock5RowsPart15Item0, case7SourceBlock5RowsPart15Item1, case7SourceBlock5RowsPart15Item2, case7SourceBlock5RowsPart15Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart15 :
    case7RowsForBlock5Part15.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart15Item0 (case7BoolAndTrue case7SourceBlock5KeysPart15Item1 (case7BoolAndTrue case7SourceBlock5KeysPart15Item2 (case7BoolAndTrue case7SourceBlock5KeysPart15Item3 rfl))))

private theorem case7SourceBlock5RowsPart16Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry122.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry142.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry143.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry144.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry123.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry124.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry125.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry145.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart16Item0 : case7RowOk ((5,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart16Item0 : decide (((5,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122 (by decide))

theorem case7SourceBlock5RowsPart16Item1 : case7RowOk ((5,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey) case7BEntry142 case7BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart16Item1 : decide (((5,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey) case7BEntry142 case7BEntryMem142 (by decide))

theorem case7SourceBlock5RowsPart16Item2 : case7RowOk ((5,⟨1,1,1,2,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,2,3⟩) : ℕ × Case7RowKey) case7BEntry143 case7BEntryMem143
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart16Item2 : decide (((5,⟨1,1,1,2,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,2,3⟩) : ℕ × Case7RowKey) case7BEntry143 case7BEntryMem143 (by decide))

theorem case7SourceBlock5RowsPart16Item3 : case7RowOk ((5,⟨1,1,1,2,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,2,0,4⟩) : ℕ × Case7RowKey) case7BEntry144 case7BEntryMem144
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart16Item3 : decide (((5,⟨1,1,1,2,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,2,0,4⟩) : ℕ × Case7RowKey) case7BEntry144 case7BEntryMem144 (by decide))

theorem case7SourceBlock5RowsPart16 : case7RowsForBlock5Part16.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part16, List.all_cons, List.all_nil, case7SourceBlock5RowsPart16Item0, case7SourceBlock5RowsPart16Item1, case7SourceBlock5RowsPart16Item2, case7SourceBlock5RowsPart16Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart16 :
    case7RowsForBlock5Part16.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart16Item0 (case7BoolAndTrue case7SourceBlock5KeysPart16Item1 (case7BoolAndTrue case7SourceBlock5KeysPart16Item2 (case7BoolAndTrue case7SourceBlock5KeysPart16Item3 rfl))))

theorem case7SourceBlock5RowsPart17Item0 : case7RowOk ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart17Item0 : decide (((5,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock5RowsPart17Item1 : case7RowOk ((5,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart17Item1 : decide (((5,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124 (by decide))

theorem case7SourceBlock5RowsPart17Item2 : case7RowOk ((5,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart17Item2 : decide (((5,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125 (by decide))

theorem case7SourceBlock5RowsPart17Item3 : case7RowOk ((5,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry145 case7BEntryMem145
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart16Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart17Item3 : decide (((5,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry145 case7BEntryMem145 (by decide))

theorem case7SourceBlock5RowsPart17 : case7RowsForBlock5Part17.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part17, List.all_cons, List.all_nil, case7SourceBlock5RowsPart17Item0, case7SourceBlock5RowsPart17Item1, case7SourceBlock5RowsPart17Item2, case7SourceBlock5RowsPart17Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart17 :
    case7RowsForBlock5Part17.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart17Item0 (case7BoolAndTrue case7SourceBlock5KeysPart17Item1 (case7BoolAndTrue case7SourceBlock5KeysPart17Item2 (case7BoolAndTrue case7SourceBlock5KeysPart17Item3 rfl))))

private theorem case7SourceBlock5RowsPart18Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry146.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry147.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry126.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry148.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry149.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry150.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry151.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry152.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart18Item0 : case7RowOk ((5,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey) case7BEntry146 case7BEntryMem146
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart18Item0 : decide (((5,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey) case7BEntry146 case7BEntryMem146 (by decide))

theorem case7SourceBlock5RowsPart18Item1 : case7RowOk ((5,⟨1,1,1,3,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,5,0⟩) : ℕ × Case7RowKey) case7BEntry147 case7BEntryMem147
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart18Item1 : decide (((5,⟨1,1,1,3,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,5,0⟩) : ℕ × Case7RowKey) case7BEntry147 case7BEntryMem147 (by decide))

theorem case7SourceBlock5RowsPart18Item2 : case7RowOk ((5,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart18Item2 : decide (((5,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126 (by decide))

theorem case7SourceBlock5RowsPart18Item3 : case7RowOk ((5,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry148 case7BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart18Item3 : decide (((5,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry148 case7BEntryMem148 (by decide))

theorem case7SourceBlock5RowsPart18 : case7RowsForBlock5Part18.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part18, List.all_cons, List.all_nil, case7SourceBlock5RowsPart18Item0, case7SourceBlock5RowsPart18Item1, case7SourceBlock5RowsPart18Item2, case7SourceBlock5RowsPart18Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart18 :
    case7RowsForBlock5Part18.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart18Item0 (case7BoolAndTrue case7SourceBlock5KeysPart18Item1 (case7BoolAndTrue case7SourceBlock5KeysPart18Item2 (case7BoolAndTrue case7SourceBlock5KeysPart18Item3 rfl))))

theorem case7SourceBlock5RowsPart19Item0 : case7RowOk ((5,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey) case7BEntry149 case7BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart19Item0 : decide (((5,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey) case7BEntry149 case7BEntryMem149 (by decide))

theorem case7SourceBlock5RowsPart19Item1 : case7RowOk ((5,⟨1,1,1,3,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,3,1⟩) : ℕ × Case7RowKey) case7BEntry150 case7BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart19Item1 : decide (((5,⟨1,1,1,3,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,3,1⟩) : ℕ × Case7RowKey) case7BEntry150 case7BEntryMem150 (by decide))

theorem case7SourceBlock5RowsPart19Item2 : case7RowOk ((5,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey) case7BEntry151 case7BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart19Item2 : decide (((5,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey) case7BEntry151 case7BEntryMem151 (by decide))

theorem case7SourceBlock5RowsPart19Item3 : case7RowOk ((5,⟨1,1,1,3,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,3,1,2⟩) : ℕ × Case7RowKey) case7BEntry152 case7BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart18Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart19Item3 : decide (((5,⟨1,1,1,3,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,3,1,2⟩) : ℕ × Case7RowKey) case7BEntry152 case7BEntryMem152 (by decide))

theorem case7SourceBlock5RowsPart19 : case7RowsForBlock5Part19.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part19, List.all_cons, List.all_nil, case7SourceBlock5RowsPart19Item0, case7SourceBlock5RowsPart19Item1, case7SourceBlock5RowsPart19Item2, case7SourceBlock5RowsPart19Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart19 :
    case7RowsForBlock5Part19.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart19Item0 (case7BoolAndTrue case7SourceBlock5KeysPart19Item1 (case7BoolAndTrue case7SourceBlock5KeysPart19Item2 (case7BoolAndTrue case7SourceBlock5KeysPart19Item3 rfl))))

private theorem case7SourceBlock5RowsPart20Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry153.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry154.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry155.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry156.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry81.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry87.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry96.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry108.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart20Item0 : case7RowOk ((5,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry153 case7BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart20Item0 : decide (((5,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry153 case7BEntryMem153 (by decide))

theorem case7SourceBlock5RowsPart20Item1 : case7RowOk ((5,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey) case7BEntry154 case7BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart20Item1 : decide (((5,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey) case7BEntry154 case7BEntryMem154 (by decide))

theorem case7SourceBlock5RowsPart20Item2 : case7RowOk ((5,⟨1,1,1,4,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,4,2,0⟩) : ℕ × Case7RowKey) case7BEntry155 case7BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart20Item2 : decide (((5,⟨1,1,1,4,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,4,2,0⟩) : ℕ × Case7RowKey) case7BEntry155 case7BEntryMem155 (by decide))

theorem case7SourceBlock5RowsPart20Item3 : case7RowOk ((5,⟨1,1,1,4,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,1,4,0,1⟩) : ℕ × Case7RowKey) case7BEntry156 case7BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart20Item3 : decide (((5,⟨1,1,1,4,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,1,4,0,1⟩) : ℕ × Case7RowKey) case7BEntry156 case7BEntryMem156 (by decide))

theorem case7SourceBlock5RowsPart20 : case7RowsForBlock5Part20.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part20, List.all_cons, List.all_nil, case7SourceBlock5RowsPart20Item0, case7SourceBlock5RowsPart20Item1, case7SourceBlock5RowsPart20Item2, case7SourceBlock5RowsPart20Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart20 :
    case7RowsForBlock5Part20.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,4,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,1,4,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart20Item0 (case7BoolAndTrue case7SourceBlock5KeysPart20Item1 (case7BoolAndTrue case7SourceBlock5KeysPart20Item2 (case7BoolAndTrue case7SourceBlock5KeysPart20Item3 rfl))))

theorem case7SourceBlock5RowsPart21Item0 : case7RowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart21Item0 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock5RowsPart21Item1 : case7RowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart21Item1 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87 (by decide))

theorem case7SourceBlock5RowsPart21Item2 : case7RowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart21Item2 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96 (by decide))

theorem case7SourceBlock5RowsPart21Item3 : case7RowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry108 case7BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart20Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart21Item3 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry108 case7BEntryMem108 (by decide))

theorem case7SourceBlock5RowsPart21 : case7RowsForBlock5Part21.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part21, List.all_cons, List.all_nil, case7SourceBlock5RowsPart21Item0, case7SourceBlock5RowsPart21Item1, case7SourceBlock5RowsPart21Item2, case7SourceBlock5RowsPart21Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart21 :
    case7RowsForBlock5Part21.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart21Item0 (case7BoolAndTrue case7SourceBlock5KeysPart21Item1 (case7BoolAndTrue case7SourceBlock5KeysPart21Item2 (case7BoolAndTrue case7SourceBlock5KeysPart21Item3 rfl))))

private theorem case7SourceBlock5RowsPart22Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry127.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry157.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry97.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry109.2))) && (((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry128.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry158.2)) && ((sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry129.2) && (sparseRow (case7LookupBlock case7BlockCache 5) case7BEntry159.2)))) = true := by decide +kernel

theorem case7SourceBlock5RowsPart22Item0 : case7RowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry127 case7BEntryMem127
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).1).1).1)
theorem case7SourceBlock5KeysPart22Item0 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry127 case7BEntryMem127 (by decide))

theorem case7SourceBlock5RowsPart22Item1 : case7RowOk ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry157 case7BEntryMem157
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).1).1).2)
theorem case7SourceBlock5KeysPart22Item1 : decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry157 case7BEntryMem157 (by decide))

theorem case7SourceBlock5RowsPart22Item2 : case7RowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).1).2).1)
theorem case7SourceBlock5KeysPart22Item2 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97 (by decide))

theorem case7SourceBlock5RowsPart22Item3 : case7RowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry109 case7BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).1).2).2)
theorem case7SourceBlock5KeysPart22Item3 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry109 case7BEntryMem109 (by decide))

theorem case7SourceBlock5RowsPart22 : case7RowsForBlock5Part22.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part22, List.all_cons, List.all_nil, case7SourceBlock5RowsPart22Item0, case7SourceBlock5RowsPart22Item1, case7SourceBlock5RowsPart22Item2, case7SourceBlock5RowsPart22Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart22 :
    case7RowsForBlock5Part22.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart22Item0 (case7BoolAndTrue case7SourceBlock5KeysPart22Item1 (case7BoolAndTrue case7SourceBlock5KeysPart22Item2 (case7BoolAndTrue case7SourceBlock5KeysPart22Item3 rfl))))

theorem case7SourceBlock5RowsPart23Item0 : case7RowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry128 case7BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).2).1).1)
theorem case7SourceBlock5KeysPart23Item0 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry128 case7BEntryMem128 (by decide))

theorem case7SourceBlock5RowsPart23Item1 : case7RowOk ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry158 case7BEntryMem158
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).2).1).2)
theorem case7SourceBlock5KeysPart23Item1 : decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry158 case7BEntryMem158 (by decide))

theorem case7SourceBlock5RowsPart23Item2 : case7RowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry129 case7BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).2).2).1)
theorem case7SourceBlock5KeysPart23Item2 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry129 case7BEntryMem129 (by decide))

theorem case7SourceBlock5RowsPart23Item3 : case7RowOk ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry159 case7BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock5RowsPart22Item0_batch).2).2).2)
theorem case7SourceBlock5KeysPart23Item3 : decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry159 case7BEntryMem159 (by decide))

theorem case7SourceBlock5RowsPart23 : case7RowsForBlock5Part23.all case7RowOk = true := by
  simp only [case7RowsForBlock5Part23, List.all_cons, List.all_nil, case7SourceBlock5RowsPart23Item0, case7SourceBlock5RowsPart23Item1, case7SourceBlock5RowsPart23Item2, case7SourceBlock5RowsPart23Item3, Bool.true_and]

theorem case7SourceBlock5KeysPart23 :
    case7RowsForBlock5Part23.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock5KeysPart23Item0 (case7BoolAndTrue case7SourceBlock5KeysPart23Item1 (case7BoolAndTrue case7SourceBlock5KeysPart23Item2 (case7BoolAndTrue case7SourceBlock5KeysPart23Item3 rfl))))

theorem case7SourceBlock5Rows :
    case7RangeCheck case7ActualBlockRowsOK 5 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock5.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock5 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart23 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart23 p hPart23
  rcases or_comm.mp (List.mem_append.mp hp) with hPart22 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart22 p hPart22
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock5RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock5RowsPart0 p hp

theorem case7SourceBlock5Keys :
    case7RangeCheck case7ActualBlockKeysOK 5 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock5 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart23 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart23 p hPart23
  rcases or_comm.mp (List.mem_append.mp hp) with hPart22 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart22 p hPart22
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock5KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock5KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
