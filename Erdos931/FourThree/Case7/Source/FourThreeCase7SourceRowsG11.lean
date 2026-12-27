module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock17Enum :
    case7RangeCheck case7RowBlockCheck 17 1 = true :=
  case7BoundedRows_check 17 (by decide +kernel)

private theorem case7SourceBlock17RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry82.2)))) = true := by decide +kernel

theorem case7SourceBlock17RowsPart0Item0 : case7RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock17KeysPart0Item0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock17RowsPart0Item1 : case7RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock17KeysPart0Item1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock17RowsPart0Item2 : case7RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock17KeysPart0Item2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock17RowsPart0Item3 : case7RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock17KeysPart0Item3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock17RowsPart0 : case7RowsForBlock17Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part0, List.all_cons, List.all_nil, case7SourceBlock17RowsPart0Item0, case7SourceBlock17RowsPart0Item1, case7SourceBlock17RowsPart0Item2, case7SourceBlock17RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart0 :
    case7RowsForBlock17Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart0Item0 (case7BoolAndTrue case7SourceBlock17KeysPart0Item1 (case7BoolAndTrue case7SourceBlock17KeysPart0Item2 (case7BoolAndTrue case7SourceBlock17KeysPart0Item3 rfl))))

theorem case7SourceBlock17RowsPart1Item0 : case7RowOk ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock17KeysPart1Item0 : decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock17RowsPart1Item1 : case7RowOk ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock17KeysPart1Item1 : decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock17RowsPart1Item2 : case7RowOk ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock17KeysPart1Item2 : decide (((17,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock17RowsPart1Item3 : case7RowOk ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock17KeysPart1Item3 : decide (((17,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock17RowsPart1 : case7RowsForBlock17Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part1, List.all_cons, List.all_nil, case7SourceBlock17RowsPart1Item0, case7SourceBlock17RowsPart1Item1, case7SourceBlock17RowsPart1Item2, case7SourceBlock17RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart1 :
    case7RowsForBlock17Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart1Item0 (case7BoolAndTrue case7SourceBlock17KeysPart1Item1 (case7BoolAndTrue case7SourceBlock17KeysPart1Item2 (case7BoolAndTrue case7SourceBlock17KeysPart1Item3 rfl))))

private theorem case7SourceBlock17RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry88.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry98.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry73.2))) && (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry75.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry83.2)))) = true := by decide +kernel

theorem case7SourceBlock17RowsPart2Item0 : case7RowOk ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock17KeysPart2Item0 : decide (((17,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock17RowsPart2Item1 : case7RowOk ((17,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock17KeysPart2Item1 : decide (((17,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98 (by decide))

theorem case7SourceBlock17RowsPart2Item2 : case7RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock17KeysPart2Item2 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock17RowsPart2Item3 : case7RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock17KeysPart2Item3 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock17RowsPart2 : case7RowsForBlock17Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part2, List.all_cons, List.all_nil, case7SourceBlock17RowsPart2Item0, case7SourceBlock17RowsPart2Item1, case7SourceBlock17RowsPart2Item2, case7SourceBlock17RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart2 :
    case7RowsForBlock17Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart2Item0 (case7BoolAndTrue case7SourceBlock17KeysPart2Item1 (case7BoolAndTrue case7SourceBlock17KeysPart2Item2 (case7BoolAndTrue case7SourceBlock17KeysPart2Item3 rfl))))

theorem case7SourceBlock17RowsPart3Item0 : case7RowOk ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock17KeysPart3Item0 : decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock17RowsPart3Item1 : case7RowOk ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock17KeysPart3Item1 : decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock17RowsPart3Item2 : case7RowOk ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock17KeysPart3Item2 : decide (((17,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock17RowsPart3Item3 : case7RowOk ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock17KeysPart3Item3 : decide (((17,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock17RowsPart3 : case7RowsForBlock17Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part3, List.all_cons, List.all_nil, case7SourceBlock17RowsPart3Item0, case7SourceBlock17RowsPart3Item1, case7SourceBlock17RowsPart3Item2, case7SourceBlock17RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart3 :
    case7RowsForBlock17Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart3Item0 (case7BoolAndTrue case7SourceBlock17KeysPart3Item1 (case7BoolAndTrue case7SourceBlock17KeysPart3Item2 (case7BoolAndTrue case7SourceBlock17KeysPart3Item3 rfl))))

private theorem case7SourceBlock17RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry89.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry99.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry78.2))) && (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry84.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry90.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry100.2)))) = true := by decide +kernel

theorem case7SourceBlock17RowsPart4Item0 : case7RowOk ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock17KeysPart4Item0 : decide (((17,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock17RowsPart4Item1 : case7RowOk ((17,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock17KeysPart4Item1 : decide (((17,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99 (by decide))

theorem case7SourceBlock17RowsPart4Item2 : case7RowOk ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock17KeysPart4Item2 : decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock17RowsPart4Item3 : case7RowOk ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock17KeysPart4Item3 : decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock17RowsPart4 : case7RowsForBlock17Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part4, List.all_cons, List.all_nil, case7SourceBlock17RowsPart4Item0, case7SourceBlock17RowsPart4Item1, case7SourceBlock17RowsPart4Item2, case7SourceBlock17RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart4 :
    case7RowsForBlock17Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart4Item0 (case7BoolAndTrue case7SourceBlock17KeysPart4Item1 (case7BoolAndTrue case7SourceBlock17KeysPart4Item2 (case7BoolAndTrue case7SourceBlock17KeysPart4Item3 rfl))))

theorem case7SourceBlock17RowsPart5Item0 : case7RowOk ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock17KeysPart5Item0 : decide (((17,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock17RowsPart5Item1 : case7RowOk ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock17KeysPart5Item1 : decide (((17,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock17RowsPart5Item2 : case7RowOk ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock17KeysPart5Item2 : decide (((17,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock17RowsPart5Item3 : case7RowOk ((17,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock17KeysPart5Item3 : decide (((17,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100 (by decide))

theorem case7SourceBlock17RowsPart5 : case7RowsForBlock17Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part5, List.all_cons, List.all_nil, case7SourceBlock17RowsPart5Item0, case7SourceBlock17RowsPart5Item1, case7SourceBlock17RowsPart5Item2, case7SourceBlock17RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart5 :
    case7RowsForBlock17Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart5Item0 (case7BoolAndTrue case7SourceBlock17KeysPart5Item1 (case7BoolAndTrue case7SourceBlock17KeysPart5Item2 (case7BoolAndTrue case7SourceBlock17KeysPart5Item3 rfl))))

private theorem case7SourceBlock17RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry85.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry91.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry101.2))) && (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry92.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry102.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry93.2)))) = true := by decide +kernel

theorem case7SourceBlock17RowsPart6Item0 : case7RowOk ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock17KeysPart6Item0 : decide (((17,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock17RowsPart6Item1 : case7RowOk ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock17KeysPart6Item1 : decide (((17,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock17RowsPart6Item2 : case7RowOk ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock17KeysPart6Item2 : decide (((17,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock17RowsPart6Item3 : case7RowOk ((17,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock17KeysPart6Item3 : decide (((17,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101 (by decide))

theorem case7SourceBlock17RowsPart6 : case7RowsForBlock17Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part6, List.all_cons, List.all_nil, case7SourceBlock17RowsPart6Item0, case7SourceBlock17RowsPart6Item1, case7SourceBlock17RowsPart6Item2, case7SourceBlock17RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart6 :
    case7RowsForBlock17Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart6Item0 (case7BoolAndTrue case7SourceBlock17KeysPart6Item1 (case7BoolAndTrue case7SourceBlock17KeysPart6Item2 (case7BoolAndTrue case7SourceBlock17KeysPart6Item3 rfl))))

theorem case7SourceBlock17RowsPart7Item0 : case7RowOk ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock17KeysPart7Item0 : decide (((17,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock17RowsPart7Item1 : case7RowOk ((17,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock17KeysPart7Item1 : decide (((17,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102 (by decide))

theorem case7SourceBlock17RowsPart7Item2 : case7RowOk ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock17KeysPart7Item2 : decide (((17,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock17RowsPart7Item3 : case7RowOk ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock17KeysPart7Item3 : decide (((17,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock17RowsPart7 : case7RowsForBlock17Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part7, List.all_cons, List.all_nil, case7SourceBlock17RowsPart7Item0, case7SourceBlock17RowsPart7Item1, case7SourceBlock17RowsPart7Item2, case7SourceBlock17RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart7 :
    case7RowsForBlock17Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart7Item0 (case7BoolAndTrue case7SourceBlock17KeysPart7Item1 (case7BoolAndTrue case7SourceBlock17KeysPart7Item2 (case7BoolAndTrue case7SourceBlock17KeysPart7Item3 rfl))))

private theorem case7SourceBlock17RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry103.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry104.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry116.2))) && (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry117.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry95.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry105.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry106.2)))) = true := by decide +kernel

theorem case7SourceBlock17RowsPart8Item0 : case7RowOk ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock17KeysPart8Item0 : decide (((17,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock17RowsPart8Item1 : case7RowOk ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock17KeysPart8Item1 : decide (((17,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock17RowsPart8Item2 : case7RowOk ((17,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock17KeysPart8Item2 : decide (((17,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104 (by decide))

theorem case7SourceBlock17RowsPart8Item3 : case7RowOk ((17,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock17KeysPart8Item3 : decide (((17,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116 (by decide))

theorem case7SourceBlock17RowsPart8 : case7RowsForBlock17Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part8, List.all_cons, List.all_nil, case7SourceBlock17RowsPart8Item0, case7SourceBlock17RowsPart8Item1, case7SourceBlock17RowsPart8Item2, case7SourceBlock17RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart8 :
    case7RowsForBlock17Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart8Item0 (case7BoolAndTrue case7SourceBlock17KeysPart8Item1 (case7BoolAndTrue case7SourceBlock17KeysPart8Item2 (case7BoolAndTrue case7SourceBlock17KeysPart8Item3 rfl))))

theorem case7SourceBlock17RowsPart9Item0 : case7RowOk ((17,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock17KeysPart9Item0 : decide (((17,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117 (by decide))

theorem case7SourceBlock17RowsPart9Item1 : case7RowOk ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock17KeysPart9Item1 : decide (((17,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock17RowsPart9Item2 : case7RowOk ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock17KeysPart9Item2 : decide (((17,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock17RowsPart9Item3 : case7RowOk ((17,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock17KeysPart9Item3 : decide (((17,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106 (by decide))

theorem case7SourceBlock17RowsPart9 : case7RowsForBlock17Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part9, List.all_cons, List.all_nil, case7SourceBlock17RowsPart9Item0, case7SourceBlock17RowsPart9Item1, case7SourceBlock17RowsPart9Item2, case7SourceBlock17RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart9 :
    case7RowsForBlock17Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart9Item0 (case7BoolAndTrue case7SourceBlock17KeysPart9Item1 (case7BoolAndTrue case7SourceBlock17KeysPart9Item2 (case7BoolAndTrue case7SourceBlock17KeysPart9Item3 rfl))))

private theorem case7SourceBlock17RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry118.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry119.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry107.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry120.2))) && (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry121.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry122.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry123.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry124.2)))) = true := by decide +kernel

theorem case7SourceBlock17RowsPart10Item0 : case7RowOk ((17,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock17KeysPart10Item0 : decide (((17,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118 (by decide))

theorem case7SourceBlock17RowsPart10Item1 : case7RowOk ((17,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock17KeysPart10Item1 : decide (((17,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119 (by decide))

theorem case7SourceBlock17RowsPart10Item2 : case7RowOk ((17,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock17KeysPart10Item2 : decide (((17,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107 (by decide))

theorem case7SourceBlock17RowsPart10Item3 : case7RowOk ((17,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock17KeysPart10Item3 : decide (((17,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120 (by decide))

theorem case7SourceBlock17RowsPart10 : case7RowsForBlock17Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part10, List.all_cons, List.all_nil, case7SourceBlock17RowsPart10Item0, case7SourceBlock17RowsPart10Item1, case7SourceBlock17RowsPart10Item2, case7SourceBlock17RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart10 :
    case7RowsForBlock17Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart10Item0 (case7BoolAndTrue case7SourceBlock17KeysPart10Item1 (case7BoolAndTrue case7SourceBlock17KeysPart10Item2 (case7BoolAndTrue case7SourceBlock17KeysPart10Item3 rfl))))

theorem case7SourceBlock17RowsPart11Item0 : case7RowOk ((17,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock17KeysPart11Item0 : decide (((17,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121 (by decide))

theorem case7SourceBlock17RowsPart11Item1 : case7RowOk ((17,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock17KeysPart11Item1 : decide (((17,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122 (by decide))

theorem case7SourceBlock17RowsPart11Item2 : case7RowOk ((17,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock17KeysPart11Item2 : decide (((17,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock17RowsPart11Item3 : case7RowOk ((17,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock17KeysPart11Item3 : decide (((17,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124 (by decide))

theorem case7SourceBlock17RowsPart11 : case7RowsForBlock17Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part11, List.all_cons, List.all_nil, case7SourceBlock17RowsPart11Item0, case7SourceBlock17RowsPart11Item1, case7SourceBlock17RowsPart11Item2, case7SourceBlock17RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart11 :
    case7RowsForBlock17Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart11Item0 (case7BoolAndTrue case7SourceBlock17KeysPart11Item1 (case7BoolAndTrue case7SourceBlock17KeysPart11Item2 (case7BoolAndTrue case7SourceBlock17KeysPart11Item3 rfl))))

private theorem case7SourceBlock17RowsPart12Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry125.2) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry145.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry126.2))) && (((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry148.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry153.2)) && ((sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry81.2) && (sparseRow (case7LookupBlock case7BlockCache 17) case7BEntry87.2)))) = true := by decide +kernel

theorem case7SourceBlock17RowsPart12Item0 : case7RowOk ((17,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart12Item0_batch).1).1)
theorem case7SourceBlock17KeysPart12Item0 : decide (((17,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125 (by decide))

theorem case7SourceBlock17RowsPart12Item1 : case7RowOk ((17,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry145 case7BEntryMem145
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock17KeysPart12Item1 : decide (((17,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry145 case7BEntryMem145 (by decide))

theorem case7SourceBlock17RowsPart12Item2 : case7RowOk ((17,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock17KeysPart12Item2 : decide (((17,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126 (by decide))

theorem case7SourceBlock17RowsPart12Item3 : case7RowOk ((17,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry148 case7BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock17KeysPart12Item3 : decide (((17,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry148 case7BEntryMem148 (by decide))

theorem case7SourceBlock17RowsPart12 : case7RowsForBlock17Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part12, List.all_cons, List.all_nil, case7SourceBlock17RowsPart12Item0, case7SourceBlock17RowsPart12Item1, case7SourceBlock17RowsPart12Item2, case7SourceBlock17RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock17KeysPart12 :
    case7RowsForBlock17Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart12Item0 (case7BoolAndTrue case7SourceBlock17KeysPart12Item1 (case7BoolAndTrue case7SourceBlock17KeysPart12Item2 (case7BoolAndTrue case7SourceBlock17KeysPart12Item3 rfl))))

theorem case7SourceBlock17RowsPart13Item0 : case7RowOk ((17,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry153 case7BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock17KeysPart13Item0 : decide (((17,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry153 case7BEntryMem153 (by decide))

theorem case7SourceBlock17RowsPart13Item1 : case7RowOk ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock17KeysPart13Item1 : decide (((17,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock17RowsPart13Item2 : case7RowOk ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock17RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock17KeysPart13Item2 : decide (((17,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87 (by decide))

theorem case7SourceBlock17RowsPart13 : case7RowsForBlock17Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock17Part13, List.all_cons, List.all_nil, case7SourceBlock17RowsPart13Item0, case7SourceBlock17RowsPart13Item1, case7SourceBlock17RowsPart13Item2, Bool.true_and]

theorem case7SourceBlock17KeysPart13 :
    case7RowsForBlock17Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((17,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock17KeysPart13Item0 (case7BoolAndTrue case7SourceBlock17KeysPart13Item1 (case7BoolAndTrue case7SourceBlock17KeysPart13Item2 rfl)))

theorem case7SourceBlock17Rows :
    case7RangeCheck case7ActualBlockRowsOK 17 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock17.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock17RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock17RowsPart0 p hp

theorem case7SourceBlock17Keys :
    case7RangeCheck case7ActualBlockKeysOK 17 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock17.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock17KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock17KeysPart0 p hp


theorem case7SourceBlock18Enum :
    case7RangeCheck case7RowBlockCheck 18 1 = true :=
  case7BoundedRows_check 18 (by decide +kernel)

private theorem case7SourceBlock18RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry6.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry7.2)))) = true := by decide +kernel

theorem case7SourceBlock18RowsPart0Item0 : case7RowOk ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock18KeysPart0Item0 : decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock18RowsPart0Item1 : case7RowOk ((18,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock18KeysPart0Item1 : decide (((18,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock18RowsPart0Item2 : case7RowOk ((18,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock18KeysPart0Item2 : decide (((18,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock18RowsPart0Item3 : case7RowOk ((18,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock18KeysPart0Item3 : decide (((18,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock18RowsPart0 : case7RowsForBlock18Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part0, List.all_cons, List.all_nil, case7SourceBlock18RowsPart0Item0, case7SourceBlock18RowsPart0Item1, case7SourceBlock18RowsPart0Item2, case7SourceBlock18RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart0 :
    case7RowsForBlock18Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart0Item0 (case7BoolAndTrue case7SourceBlock18KeysPart0Item1 (case7BoolAndTrue case7SourceBlock18KeysPart0Item2 (case7BoolAndTrue case7SourceBlock18KeysPart0Item3 rfl))))

theorem case7SourceBlock18RowsPart1Item0 : case7RowOk ((18,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock18KeysPart1Item0 : decide (((18,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock18RowsPart1Item1 : case7RowOk ((18,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock18KeysPart1Item1 : decide (((18,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock18RowsPart1Item2 : case7RowOk ((18,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock18KeysPart1Item2 : decide (((18,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock18RowsPart1Item3 : case7RowOk ((18,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock18KeysPart1Item3 : decide (((18,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7 (by decide))

theorem case7SourceBlock18RowsPart1 : case7RowsForBlock18Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part1, List.all_cons, List.all_nil, case7SourceBlock18RowsPart1Item0, case7SourceBlock18RowsPart1Item1, case7SourceBlock18RowsPart1Item2, case7SourceBlock18RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart1 :
    case7RowsForBlock18Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart1Item0 (case7BoolAndTrue case7SourceBlock18KeysPart1Item1 (case7BoolAndTrue case7SourceBlock18KeysPart1Item2 (case7BoolAndTrue case7SourceBlock18KeysPart1Item3 rfl))))

private theorem case7SourceBlock18RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry12.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry13.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry14.2))) && (((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry15.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry16.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry21.2)))) = true := by decide +kernel

theorem case7SourceBlock18RowsPart2Item0 : case7RowOk ((18,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock18KeysPart2Item0 : decide (((18,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock18RowsPart2Item1 : case7RowOk ((18,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock18KeysPart2Item1 : decide (((18,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock18RowsPart2Item2 : case7RowOk ((18,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock18KeysPart2Item2 : decide (((18,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock18RowsPart2Item3 : case7RowOk ((18,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock18KeysPart2Item3 : decide (((18,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock18RowsPart2 : case7RowsForBlock18Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part2, List.all_cons, List.all_nil, case7SourceBlock18RowsPart2Item0, case7SourceBlock18RowsPart2Item1, case7SourceBlock18RowsPart2Item2, case7SourceBlock18RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart2 :
    case7RowsForBlock18Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart2Item0 (case7BoolAndTrue case7SourceBlock18KeysPart2Item1 (case7BoolAndTrue case7SourceBlock18KeysPart2Item2 (case7BoolAndTrue case7SourceBlock18KeysPart2Item3 rfl))))

theorem case7SourceBlock18RowsPart3Item0 : case7RowOk ((18,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock18KeysPart3Item0 : decide (((18,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock18RowsPart3Item1 : case7RowOk ((18,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock18KeysPart3Item1 : decide (((18,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16 (by decide))

theorem case7SourceBlock18RowsPart3Item2 : case7RowOk ((18,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock18KeysPart3Item2 : decide (((18,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock18RowsPart3Item3 : case7RowOk ((18,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock18KeysPart3Item3 : decide (((18,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock18RowsPart3 : case7RowsForBlock18Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part3, List.all_cons, List.all_nil, case7SourceBlock18RowsPart3Item0, case7SourceBlock18RowsPart3Item1, case7SourceBlock18RowsPart3Item2, case7SourceBlock18RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart3 :
    case7RowsForBlock18Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart3Item0 (case7BoolAndTrue case7SourceBlock18KeysPart3Item1 (case7BoolAndTrue case7SourceBlock18KeysPart3Item2 (case7BoolAndTrue case7SourceBlock18KeysPart3Item3 rfl))))

private theorem case7SourceBlock18RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry22.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry23.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry27.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry28.2))) && (((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry37.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry38.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry39.2)))) = true := by decide +kernel

theorem case7SourceBlock18RowsPart4Item0 : case7RowOk ((18,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock18KeysPart4Item0 : decide (((18,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock18RowsPart4Item1 : case7RowOk ((18,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock18KeysPart4Item1 : decide (((18,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23 (by decide))

theorem case7SourceBlock18RowsPart4Item2 : case7RowOk ((18,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock18KeysPart4Item2 : decide (((18,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock18RowsPart4Item3 : case7RowOk ((18,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock18KeysPart4Item3 : decide (((18,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28 (by decide))

theorem case7SourceBlock18RowsPart4 : case7RowsForBlock18Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part4, List.all_cons, List.all_nil, case7SourceBlock18RowsPart4Item0, case7SourceBlock18RowsPart4Item1, case7SourceBlock18RowsPart4Item2, case7SourceBlock18RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart4 :
    case7RowsForBlock18Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart4Item0 (case7BoolAndTrue case7SourceBlock18KeysPart4Item1 (case7BoolAndTrue case7SourceBlock18KeysPart4Item2 (case7BoolAndTrue case7SourceBlock18KeysPart4Item3 rfl))))

theorem case7SourceBlock18RowsPart5Item0 : case7RowOk ((18,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock18KeysPart5Item0 : decide (((18,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock18RowsPart5Item1 : case7RowOk ((18,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock18KeysPart5Item1 : decide (((18,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock18RowsPart5Item2 : case7RowOk ((18,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock18KeysPart5Item2 : decide (((18,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38 (by decide))

theorem case7SourceBlock18RowsPart5Item3 : case7RowOk ((18,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock18KeysPart5Item3 : decide (((18,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39 (by decide))

theorem case7SourceBlock18RowsPart5 : case7RowsForBlock18Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part5, List.all_cons, List.all_nil, case7SourceBlock18RowsPart5Item0, case7SourceBlock18RowsPart5Item1, case7SourceBlock18RowsPart5Item2, case7SourceBlock18RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart5 :
    case7RowsForBlock18Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart5Item0 (case7BoolAndTrue case7SourceBlock18KeysPart5Item1 (case7BoolAndTrue case7SourceBlock18KeysPart5Item2 (case7BoolAndTrue case7SourceBlock18KeysPart5Item3 rfl))))

private theorem case7SourceBlock18RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry43.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry44.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry66.2))) && (((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry68.2)) && ((sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 18) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock18RowsPart6Item0 : case7RowOk ((18,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock18KeysPart6Item0 : decide (((18,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43 (by decide))

theorem case7SourceBlock18RowsPart6Item1 : case7RowOk ((18,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock18KeysPart6Item1 : decide (((18,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44 (by decide))

theorem case7SourceBlock18RowsPart6Item2 : case7RowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock18KeysPart6Item2 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock18RowsPart6Item3 : case7RowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock18KeysPart6Item3 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock18RowsPart6 : case7RowsForBlock18Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part6, List.all_cons, List.all_nil, case7SourceBlock18RowsPart6Item0, case7SourceBlock18RowsPart6Item1, case7SourceBlock18RowsPart6Item2, case7SourceBlock18RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart6 :
    case7RowsForBlock18Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart6Item0 (case7BoolAndTrue case7SourceBlock18KeysPart6Item1 (case7BoolAndTrue case7SourceBlock18KeysPart6Item2 (case7BoolAndTrue case7SourceBlock18KeysPart6Item3 rfl))))

theorem case7SourceBlock18RowsPart7Item0 : case7RowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock18KeysPart7Item0 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock18RowsPart7Item1 : case7RowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock18KeysPart7Item1 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock18RowsPart7Item2 : case7RowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock18KeysPart7Item2 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock18RowsPart7Item3 : case7RowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock18RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock18KeysPart7Item3 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock18RowsPart7 : case7RowsForBlock18Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock18Part7, List.all_cons, List.all_nil, case7SourceBlock18RowsPart7Item0, case7SourceBlock18RowsPart7Item1, case7SourceBlock18RowsPart7Item2, case7SourceBlock18RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock18KeysPart7 :
    case7RowsForBlock18Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock18KeysPart7Item0 (case7BoolAndTrue case7SourceBlock18KeysPart7Item1 (case7BoolAndTrue case7SourceBlock18KeysPart7Item2 (case7BoolAndTrue case7SourceBlock18KeysPart7Item3 rfl))))

theorem case7SourceBlock18Rows :
    case7RangeCheck case7ActualBlockRowsOK 18 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock18.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock18RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock18RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock18RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock18RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock18RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock18RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock18RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock18RowsPart0 p hp

theorem case7SourceBlock18Keys :
    case7RangeCheck case7ActualBlockKeysOK 18 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock18.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock18KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock18KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock18KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock18KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock18KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock18KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock18KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock18KeysPart0 p hp


theorem case7SourceBlock19Enum :
    case7RangeCheck case7RowBlockCheck 19 1 = true :=
  case7BoundedRows_check 19 (by decide +kernel)

private theorem case7SourceBlock19RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry12.2)))) = true := by decide +kernel

theorem case7SourceBlock19RowsPart0Item0 : case7RowOk ((19,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock19KeysPart0Item0 : decide (((19,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock19RowsPart0Item1 : case7RowOk ((19,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock19KeysPart0Item1 : decide (((19,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock19RowsPart0Item2 : case7RowOk ((19,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock19KeysPart0Item2 : decide (((19,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock19RowsPart0Item3 : case7RowOk ((19,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock19KeysPart0Item3 : decide (((19,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock19RowsPart0 : case7RowsForBlock19Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock19Part0, List.all_cons, List.all_nil, case7SourceBlock19RowsPart0Item0, case7SourceBlock19RowsPart0Item1, case7SourceBlock19RowsPart0Item2, case7SourceBlock19RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock19KeysPart0 :
    case7RowsForBlock19Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock19KeysPart0Item0 (case7BoolAndTrue case7SourceBlock19KeysPart0Item1 (case7BoolAndTrue case7SourceBlock19KeysPart0Item2 (case7BoolAndTrue case7SourceBlock19KeysPart0Item3 rfl))))

theorem case7SourceBlock19RowsPart1Item0 : case7RowOk ((19,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock19KeysPart1Item0 : decide (((19,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock19RowsPart1Item1 : case7RowOk ((19,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock19KeysPart1Item1 : decide (((19,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock19RowsPart1Item2 : case7RowOk ((19,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock19KeysPart1Item2 : decide (((19,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock19RowsPart1Item3 : case7RowOk ((19,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock19KeysPart1Item3 : decide (((19,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock19RowsPart1 : case7RowsForBlock19Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock19Part1, List.all_cons, List.all_nil, case7SourceBlock19RowsPart1Item0, case7SourceBlock19RowsPart1Item1, case7SourceBlock19RowsPart1Item2, case7SourceBlock19RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock19KeysPart1 :
    case7RowsForBlock19Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock19KeysPart1Item0 (case7BoolAndTrue case7SourceBlock19KeysPart1Item1 (case7BoolAndTrue case7SourceBlock19KeysPart1Item2 (case7BoolAndTrue case7SourceBlock19KeysPart1Item3 rfl))))

private theorem case7SourceBlock19RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry13.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry14.2)) && ((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry21.2))) && (((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry68.2)))) = true := by decide +kernel

theorem case7SourceBlock19RowsPart2Item0 : case7RowOk ((19,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock19KeysPart2Item0 : decide (((19,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock19RowsPart2Item1 : case7RowOk ((19,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock19KeysPart2Item1 : decide (((19,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock19RowsPart2Item2 : case7RowOk ((19,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock19KeysPart2Item2 : decide (((19,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock19RowsPart2Item3 : case7RowOk ((19,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock19KeysPart2Item3 : decide (((19,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock19RowsPart2 : case7RowsForBlock19Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock19Part2, List.all_cons, List.all_nil, case7SourceBlock19RowsPart2Item0, case7SourceBlock19RowsPart2Item1, case7SourceBlock19RowsPart2Item2, case7SourceBlock19RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock19KeysPart2 :
    case7RowsForBlock19Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock19KeysPart2Item0 (case7BoolAndTrue case7SourceBlock19KeysPart2Item1 (case7BoolAndTrue case7SourceBlock19KeysPart2Item2 (case7BoolAndTrue case7SourceBlock19KeysPart2Item3 rfl))))

theorem case7SourceBlock19RowsPart3Item0 : case7RowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock19KeysPart3Item0 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock19RowsPart3Item1 : case7RowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock19KeysPart3Item1 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock19RowsPart3Item2 : case7RowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock19KeysPart3Item2 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock19RowsPart3Item3 : case7RowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock19KeysPart3Item3 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock19RowsPart3 : case7RowsForBlock19Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock19Part3, List.all_cons, List.all_nil, case7SourceBlock19RowsPart3Item0, case7SourceBlock19RowsPart3Item1, case7SourceBlock19RowsPart3Item2, case7SourceBlock19RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock19KeysPart3 :
    case7RowsForBlock19Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock19KeysPart3Item0 (case7BoolAndTrue case7SourceBlock19KeysPart3Item1 (case7BoolAndTrue case7SourceBlock19KeysPart3Item2 (case7BoolAndTrue case7SourceBlock19KeysPart3Item3 rfl))))

private theorem case7SourceBlock19RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry73.2) && ((sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 19) case7BEntry77.2)))) = true := by decide +kernel

theorem case7SourceBlock19RowsPart4Item0 : case7RowOk ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart4Item0_batch).1).1)
theorem case7SourceBlock19KeysPart4Item0 : decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock19RowsPart4Item1 : case7RowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart4Item0_batch).1).2)
theorem case7SourceBlock19KeysPart4Item1 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock19RowsPart4Item2 : case7RowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart4Item0_batch).2).1)
theorem case7SourceBlock19KeysPart4Item2 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock19RowsPart4Item3 : case7RowOk ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock19KeysPart4Item3 : decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock19RowsPart4 : case7RowsForBlock19Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock19Part4, List.all_cons, List.all_nil, case7SourceBlock19RowsPart4Item0, case7SourceBlock19RowsPart4Item1, case7SourceBlock19RowsPart4Item2, case7SourceBlock19RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock19KeysPart4 :
    case7RowsForBlock19Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock19KeysPart4Item0 (case7BoolAndTrue case7SourceBlock19KeysPart4Item1 (case7BoolAndTrue case7SourceBlock19KeysPart4Item2 (case7BoolAndTrue case7SourceBlock19KeysPart4Item3 rfl))))

theorem case7SourceBlock19RowsPart5Item0 : case7RowOk ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock19RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock19KeysPart5Item0 : decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock19RowsPart5 : case7RowsForBlock19Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock19Part5, List.all_cons, List.all_nil, case7SourceBlock19RowsPart5Item0, Bool.true_and]

theorem case7SourceBlock19KeysPart5 :
    case7RowsForBlock19Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock19KeysPart5Item0 rfl)

theorem case7SourceBlock19Rows :
    case7RangeCheck case7ActualBlockRowsOK 19 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock19.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock19RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock19RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock19RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock19RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock19RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock19RowsPart0 p hp

theorem case7SourceBlock19Keys :
    case7RangeCheck case7ActualBlockKeysOK 19 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock19.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock19KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock19KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock19KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock19KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock19KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock19KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
