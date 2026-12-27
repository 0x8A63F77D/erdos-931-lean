module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock11Enum :
    case7RangeCheck case7RowBlockCheck 11 1 = true :=
  case7BoundedRows_check 11 (by decide +kernel)

private theorem case7SourceBlock11RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry82.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart0Item0 : case7RowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart0Item0 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock11RowsPart0Item1 : case7RowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart0Item1 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock11RowsPart0Item2 : case7RowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart0Item2 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock11RowsPart0Item3 : case7RowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart0Item3 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock11RowsPart0 : case7RowsForBlock11Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part0, List.all_cons, List.all_nil, case7SourceBlock11RowsPart0Item0, case7SourceBlock11RowsPart0Item1, case7SourceBlock11RowsPart0Item2, case7SourceBlock11RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart0 :
    case7RowsForBlock11Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart0Item0 (case7BoolAndTrue case7SourceBlock11KeysPart0Item1 (case7BoolAndTrue case7SourceBlock11KeysPart0Item2 (case7BoolAndTrue case7SourceBlock11KeysPart0Item3 rfl))))

theorem case7SourceBlock11RowsPart1Item0 : case7RowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart1Item0 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock11RowsPart1Item1 : case7RowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart1Item1 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock11RowsPart1Item2 : case7RowOk ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart1Item2 : decide (((11,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock11RowsPart1Item3 : case7RowOk ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart1Item3 : decide (((11,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock11RowsPart1 : case7RowsForBlock11Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part1, List.all_cons, List.all_nil, case7SourceBlock11RowsPart1Item0, case7SourceBlock11RowsPart1Item1, case7SourceBlock11RowsPart1Item2, case7SourceBlock11RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart1 :
    case7RowsForBlock11Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart1Item0 (case7BoolAndTrue case7SourceBlock11KeysPart1Item1 (case7BoolAndTrue case7SourceBlock11KeysPart1Item2 (case7BoolAndTrue case7SourceBlock11KeysPart1Item3 rfl))))

private theorem case7SourceBlock11RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry88.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry98.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry110.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry72.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry74.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry76.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart2Item0 : case7RowOk ((11,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart2Item0 : decide (((11,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock11RowsPart2Item1 : case7RowOk ((11,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart2Item1 : decide (((11,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98 (by decide))

theorem case7SourceBlock11RowsPart2Item2 : case7RowOk ((11,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry110 case7BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart2Item2 : decide (((11,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry110 case7BEntryMem110 (by decide))

theorem case7SourceBlock11RowsPart2Item3 : case7RowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart2Item3 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock11RowsPart2 : case7RowsForBlock11Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part2, List.all_cons, List.all_nil, case7SourceBlock11RowsPart2Item0, case7SourceBlock11RowsPart2Item1, case7SourceBlock11RowsPart2Item2, case7SourceBlock11RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart2 :
    case7RowsForBlock11Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart2Item0 (case7BoolAndTrue case7SourceBlock11KeysPart2Item1 (case7BoolAndTrue case7SourceBlock11KeysPart2Item2 (case7BoolAndTrue case7SourceBlock11KeysPart2Item3 rfl))))

theorem case7SourceBlock11RowsPart3Item0 : case7RowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart3Item0 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock11RowsPart3Item1 : case7RowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart3Item1 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock11RowsPart3Item2 : case7RowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart3Item2 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock11RowsPart3Item3 : case7RowOk ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart3Item3 : decide (((11,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock11RowsPart3 : case7RowsForBlock11Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part3, List.all_cons, List.all_nil, case7SourceBlock11RowsPart3Item0, case7SourceBlock11RowsPart3Item1, case7SourceBlock11RowsPart3Item2, case7SourceBlock11RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart3 :
    case7RowsForBlock11Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart3Item0 (case7BoolAndTrue case7SourceBlock11KeysPart3Item1 (case7BoolAndTrue case7SourceBlock11KeysPart3Item2 (case7BoolAndTrue case7SourceBlock11KeysPart3Item3 rfl))))

private theorem case7SourceBlock11RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry83.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry89.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry99.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry111.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry78.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry84.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart4Item0 : case7RowOk ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart4Item0 : decide (((11,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock11RowsPart4Item1 : case7RowOk ((11,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart4Item1 : decide (((11,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock11RowsPart4Item2 : case7RowOk ((11,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart4Item2 : decide (((11,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99 (by decide))

theorem case7SourceBlock11RowsPart4Item3 : case7RowOk ((11,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry111 case7BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart4Item3 : decide (((11,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry111 case7BEntryMem111 (by decide))

theorem case7SourceBlock11RowsPart4 : case7RowsForBlock11Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part4, List.all_cons, List.all_nil, case7SourceBlock11RowsPart4Item0, case7SourceBlock11RowsPart4Item1, case7SourceBlock11RowsPart4Item2, case7SourceBlock11RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart4 :
    case7RowsForBlock11Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart4Item0 (case7BoolAndTrue case7SourceBlock11KeysPart4Item1 (case7BoolAndTrue case7SourceBlock11KeysPart4Item2 (case7BoolAndTrue case7SourceBlock11KeysPart4Item3 rfl))))

theorem case7SourceBlock11RowsPart5Item0 : case7RowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart5Item0 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock11RowsPart5Item1 : case7RowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart5Item1 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock11RowsPart5Item2 : case7RowOk ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart5Item2 : decide (((11,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock11RowsPart5Item3 : case7RowOk ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart5Item3 : decide (((11,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock11RowsPart5 : case7RowsForBlock11Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part5, List.all_cons, List.all_nil, case7SourceBlock11RowsPart5Item0, case7SourceBlock11RowsPart5Item1, case7SourceBlock11RowsPart5Item2, case7SourceBlock11RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart5 :
    case7RowsForBlock11Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart5Item0 (case7BoolAndTrue case7SourceBlock11KeysPart5Item1 (case7BoolAndTrue case7SourceBlock11KeysPart5Item2 (case7BoolAndTrue case7SourceBlock11KeysPart5Item3 rfl))))

private theorem case7SourceBlock11RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry90.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry100.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry112.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry80.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry85.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry91.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry101.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry113.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart6Item0 : case7RowOk ((11,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart6Item0 : decide (((11,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock11RowsPart6Item1 : case7RowOk ((11,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart6Item1 : decide (((11,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100 (by decide))

theorem case7SourceBlock11RowsPart6Item2 : case7RowOk ((11,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry112 case7BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart6Item2 : decide (((11,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry112 case7BEntryMem112 (by decide))

theorem case7SourceBlock11RowsPart6Item3 : case7RowOk ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart6Item3 : decide (((11,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock11RowsPart6 : case7RowsForBlock11Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part6, List.all_cons, List.all_nil, case7SourceBlock11RowsPart6Item0, case7SourceBlock11RowsPart6Item1, case7SourceBlock11RowsPart6Item2, case7SourceBlock11RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart6 :
    case7RowsForBlock11Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart6Item0 (case7BoolAndTrue case7SourceBlock11KeysPart6Item1 (case7BoolAndTrue case7SourceBlock11KeysPart6Item2 (case7BoolAndTrue case7SourceBlock11KeysPart6Item3 rfl))))

theorem case7SourceBlock11RowsPart7Item0 : case7RowOk ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart7Item0 : decide (((11,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock11RowsPart7Item1 : case7RowOk ((11,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart7Item1 : decide (((11,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock11RowsPart7Item2 : case7RowOk ((11,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart7Item2 : decide (((11,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101 (by decide))

theorem case7SourceBlock11RowsPart7Item3 : case7RowOk ((11,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry113 case7BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart7Item3 : decide (((11,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry113 case7BEntryMem113 (by decide))

theorem case7SourceBlock11RowsPart7 : case7RowsForBlock11Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part7, List.all_cons, List.all_nil, case7SourceBlock11RowsPart7Item0, case7SourceBlock11RowsPart7Item1, case7SourceBlock11RowsPart7Item2, case7SourceBlock11RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart7 :
    case7RowsForBlock11Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart7Item0 (case7BoolAndTrue case7SourceBlock11KeysPart7Item1 (case7BoolAndTrue case7SourceBlock11KeysPart7Item2 (case7BoolAndTrue case7SourceBlock11KeysPart7Item3 rfl))))

private theorem case7SourceBlock11RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry92.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry102.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry114.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry115.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry93.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry103.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart8Item0 : case7RowOk ((11,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart8Item0 : decide (((11,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock11RowsPart8Item1 : case7RowOk ((11,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart8Item1 : decide (((11,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102 (by decide))

theorem case7SourceBlock11RowsPart8Item2 : case7RowOk ((11,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry114 case7BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart8Item2 : decide (((11,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry114 case7BEntryMem114 (by decide))

theorem case7SourceBlock11RowsPart8Item3 : case7RowOk ((11,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry115 case7BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart8Item3 : decide (((11,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry115 case7BEntryMem115 (by decide))

theorem case7SourceBlock11RowsPart8 : case7RowsForBlock11Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part8, List.all_cons, List.all_nil, case7SourceBlock11RowsPart8Item0, case7SourceBlock11RowsPart8Item1, case7SourceBlock11RowsPart8Item2, case7SourceBlock11RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart8 :
    case7RowsForBlock11Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart8Item0 (case7BoolAndTrue case7SourceBlock11KeysPart8Item1 (case7BoolAndTrue case7SourceBlock11KeysPart8Item2 (case7BoolAndTrue case7SourceBlock11KeysPart8Item3 rfl))))

theorem case7SourceBlock11RowsPart9Item0 : case7RowOk ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart9Item0 : decide (((11,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock11RowsPart9Item1 : case7RowOk ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart9Item1 : decide (((11,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock11RowsPart9Item2 : case7RowOk ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart9Item2 : decide (((11,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock11RowsPart9Item3 : case7RowOk ((11,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart9Item3 : decide (((11,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock11RowsPart9 : case7RowsForBlock11Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part9, List.all_cons, List.all_nil, case7SourceBlock11RowsPart9Item0, case7SourceBlock11RowsPart9Item1, case7SourceBlock11RowsPart9Item2, case7SourceBlock11RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart9 :
    case7RowsForBlock11Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart9Item0 (case7BoolAndTrue case7SourceBlock11KeysPart9Item1 (case7BoolAndTrue case7SourceBlock11KeysPart9Item2 (case7BoolAndTrue case7SourceBlock11KeysPart9Item3 rfl))))

private theorem case7SourceBlock11RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry104.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry116.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry117.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry136.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry95.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry105.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry106.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry118.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart10Item0 : case7RowOk ((11,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart10Item0 : decide (((11,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104 (by decide))

theorem case7SourceBlock11RowsPart10Item1 : case7RowOk ((11,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart10Item1 : decide (((11,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116 (by decide))

theorem case7SourceBlock11RowsPart10Item2 : case7RowOk ((11,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart10Item2 : decide (((11,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117 (by decide))

theorem case7SourceBlock11RowsPart10Item3 : case7RowOk ((11,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey) case7BEntry136 case7BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart10Item3 : decide (((11,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey) case7BEntry136 case7BEntryMem136 (by decide))

theorem case7SourceBlock11RowsPart10 : case7RowsForBlock11Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part10, List.all_cons, List.all_nil, case7SourceBlock11RowsPart10Item0, case7SourceBlock11RowsPart10Item1, case7SourceBlock11RowsPart10Item2, case7SourceBlock11RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart10 :
    case7RowsForBlock11Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart10Item0 (case7BoolAndTrue case7SourceBlock11KeysPart10Item1 (case7BoolAndTrue case7SourceBlock11KeysPart10Item2 (case7BoolAndTrue case7SourceBlock11KeysPart10Item3 rfl))))

theorem case7SourceBlock11RowsPart11Item0 : case7RowOk ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart11Item0 : decide (((11,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock11RowsPart11Item1 : case7RowOk ((11,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart11Item1 : decide (((11,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock11RowsPart11Item2 : case7RowOk ((11,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart11Item2 : decide (((11,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106 (by decide))

theorem case7SourceBlock11RowsPart11Item3 : case7RowOk ((11,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart11Item3 : decide (((11,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118 (by decide))

theorem case7SourceBlock11RowsPart11 : case7RowsForBlock11Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part11, List.all_cons, List.all_nil, case7SourceBlock11RowsPart11Item0, case7SourceBlock11RowsPart11Item1, case7SourceBlock11RowsPart11Item2, case7SourceBlock11RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart11 :
    case7RowsForBlock11Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart11Item0 (case7BoolAndTrue case7SourceBlock11KeysPart11Item1 (case7BoolAndTrue case7SourceBlock11KeysPart11Item2 (case7BoolAndTrue case7SourceBlock11KeysPart11Item3 rfl))))

private theorem case7SourceBlock11RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry119.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry138.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry107.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry120.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry121.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry140.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry122.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry142.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart12Item0 : case7RowOk ((11,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart12Item0 : decide (((11,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119 (by decide))

theorem case7SourceBlock11RowsPart12Item1 : case7RowOk ((11,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey) case7BEntry138 case7BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart12Item1 : decide (((11,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey) case7BEntry138 case7BEntryMem138 (by decide))

theorem case7SourceBlock11RowsPart12Item2 : case7RowOk ((11,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart12Item2 : decide (((11,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107 (by decide))

theorem case7SourceBlock11RowsPart12Item3 : case7RowOk ((11,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart12Item3 : decide (((11,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120 (by decide))

theorem case7SourceBlock11RowsPart12 : case7RowsForBlock11Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part12, List.all_cons, List.all_nil, case7SourceBlock11RowsPart12Item0, case7SourceBlock11RowsPart12Item1, case7SourceBlock11RowsPart12Item2, case7SourceBlock11RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart12 :
    case7RowsForBlock11Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart12Item0 (case7BoolAndTrue case7SourceBlock11KeysPart12Item1 (case7BoolAndTrue case7SourceBlock11KeysPart12Item2 (case7BoolAndTrue case7SourceBlock11KeysPart12Item3 rfl))))

theorem case7SourceBlock11RowsPart13Item0 : case7RowOk ((11,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart13Item0 : decide (((11,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121 (by decide))

theorem case7SourceBlock11RowsPart13Item1 : case7RowOk ((11,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey) case7BEntry140 case7BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart13Item1 : decide (((11,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey) case7BEntry140 case7BEntryMem140 (by decide))

theorem case7SourceBlock11RowsPart13Item2 : case7RowOk ((11,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart13Item2 : decide (((11,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122 (by decide))

theorem case7SourceBlock11RowsPart13Item3 : case7RowOk ((11,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey) case7BEntry142 case7BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart13Item3 : decide (((11,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey) case7BEntry142 case7BEntryMem142 (by decide))

theorem case7SourceBlock11RowsPart13 : case7RowsForBlock11Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part13, List.all_cons, List.all_nil, case7SourceBlock11RowsPart13Item0, case7SourceBlock11RowsPart13Item1, case7SourceBlock11RowsPart13Item2, case7SourceBlock11RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart13 :
    case7RowsForBlock11Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart13Item0 (case7BoolAndTrue case7SourceBlock11KeysPart13Item1 (case7BoolAndTrue case7SourceBlock11KeysPart13Item2 (case7BoolAndTrue case7SourceBlock11KeysPart13Item3 rfl))))

private theorem case7SourceBlock11RowsPart14Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry123.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry124.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry125.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry145.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry146.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry126.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry148.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry149.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart14Item0 : case7RowOk ((11,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart14Item0 : decide (((11,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock11RowsPart14Item1 : case7RowOk ((11,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart14Item1 : decide (((11,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124 (by decide))

theorem case7SourceBlock11RowsPart14Item2 : case7RowOk ((11,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart14Item2 : decide (((11,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125 (by decide))

theorem case7SourceBlock11RowsPart14Item3 : case7RowOk ((11,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry145 case7BEntryMem145
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart14Item3 : decide (((11,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry145 case7BEntryMem145 (by decide))

theorem case7SourceBlock11RowsPart14 : case7RowsForBlock11Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part14, List.all_cons, List.all_nil, case7SourceBlock11RowsPart14Item0, case7SourceBlock11RowsPart14Item1, case7SourceBlock11RowsPart14Item2, case7SourceBlock11RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart14 :
    case7RowsForBlock11Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart14Item0 (case7BoolAndTrue case7SourceBlock11KeysPart14Item1 (case7BoolAndTrue case7SourceBlock11KeysPart14Item2 (case7BoolAndTrue case7SourceBlock11KeysPart14Item3 rfl))))

theorem case7SourceBlock11RowsPart15Item0 : case7RowOk ((11,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey) case7BEntry146 case7BEntryMem146
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart15Item0 : decide (((11,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey) case7BEntry146 case7BEntryMem146 (by decide))

theorem case7SourceBlock11RowsPart15Item1 : case7RowOk ((11,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart15Item1 : decide (((11,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126 (by decide))

theorem case7SourceBlock11RowsPart15Item2 : case7RowOk ((11,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry148 case7BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart15Item2 : decide (((11,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry148 case7BEntryMem148 (by decide))

theorem case7SourceBlock11RowsPart15Item3 : case7RowOk ((11,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey) case7BEntry149 case7BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart14Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart15Item3 : decide (((11,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey) case7BEntry149 case7BEntryMem149 (by decide))

theorem case7SourceBlock11RowsPart15 : case7RowsForBlock11Part15.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part15, List.all_cons, List.all_nil, case7SourceBlock11RowsPart15Item0, case7SourceBlock11RowsPart15Item1, case7SourceBlock11RowsPart15Item2, case7SourceBlock11RowsPart15Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart15 :
    case7RowsForBlock11Part15.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,3,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart15Item0 (case7BoolAndTrue case7SourceBlock11KeysPart15Item1 (case7BoolAndTrue case7SourceBlock11KeysPart15Item2 (case7BoolAndTrue case7SourceBlock11KeysPart15Item3 rfl))))

private theorem case7SourceBlock11RowsPart16Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry151.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry153.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry154.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry81.2))) && (((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry87.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry96.2)) && ((sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry108.2) && (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry97.2)))) = true := by decide +kernel

theorem case7SourceBlock11RowsPart16Item0 : case7RowOk ((11,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey) case7BEntry151 case7BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).1).1).1)
theorem case7SourceBlock11KeysPart16Item0 : decide (((11,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey) case7BEntry151 case7BEntryMem151 (by decide))

theorem case7SourceBlock11RowsPart16Item1 : case7RowOk ((11,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry153 case7BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).1).1).2)
theorem case7SourceBlock11KeysPart16Item1 : decide (((11,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry153 case7BEntryMem153 (by decide))

theorem case7SourceBlock11RowsPart16Item2 : case7RowOk ((11,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey) case7BEntry154 case7BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).1).2).1)
theorem case7SourceBlock11KeysPart16Item2 : decide (((11,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey) case7BEntry154 case7BEntryMem154 (by decide))

theorem case7SourceBlock11RowsPart16Item3 : case7RowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).1).2).2)
theorem case7SourceBlock11KeysPart16Item3 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock11RowsPart16 : case7RowsForBlock11Part16.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part16, List.all_cons, List.all_nil, case7SourceBlock11RowsPart16Item0, case7SourceBlock11RowsPart16Item1, case7SourceBlock11RowsPart16Item2, case7SourceBlock11RowsPart16Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart16 :
    case7RowsForBlock11Part16.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,3,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,1,4,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart16Item0 (case7BoolAndTrue case7SourceBlock11KeysPart16Item1 (case7BoolAndTrue case7SourceBlock11KeysPart16Item2 (case7BoolAndTrue case7SourceBlock11KeysPart16Item3 rfl))))

theorem case7SourceBlock11RowsPart17Item0 : case7RowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).2).1).1)
theorem case7SourceBlock11KeysPart17Item0 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87 (by decide))

theorem case7SourceBlock11RowsPart17Item1 : case7RowOk ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).2).1).2)
theorem case7SourceBlock11KeysPart17Item1 : decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96 (by decide))

theorem case7SourceBlock11RowsPart17Item2 : case7RowOk ((11,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry108 case7BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).2).2).1)
theorem case7SourceBlock11KeysPart17Item2 : decide (((11,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry108 case7BEntryMem108 (by decide))

theorem case7SourceBlock11RowsPart17Item3 : case7RowOk ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock11RowsPart16Item0_batch).2).2).2)
theorem case7SourceBlock11KeysPart17Item3 : decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97 (by decide))

theorem case7SourceBlock11RowsPart17 : case7RowsForBlock11Part17.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part17, List.all_cons, List.all_nil, case7SourceBlock11RowsPart17Item0, case7SourceBlock11RowsPart17Item1, case7SourceBlock11RowsPart17Item2, case7SourceBlock11RowsPart17Item3, Bool.true_and]

theorem case7SourceBlock11KeysPart17 :
    case7RowsForBlock11Part17.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart17Item0 (case7BoolAndTrue case7SourceBlock11KeysPart17Item1 (case7BoolAndTrue case7SourceBlock11KeysPart17Item2 (case7BoolAndTrue case7SourceBlock11KeysPart17Item3 rfl))))

private theorem case7SourceBlock11RowsPart18Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 11) case7BEntry109.2) = true := by decide +kernel

theorem case7SourceBlock11RowsPart18Item0 : case7RowOk ((11,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((11,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry109 case7BEntryMem109
    (by decide) (sparseRow_zero case7SourceBlock11RowsPart18Item0_batch)
theorem case7SourceBlock11KeysPart18Item0 : decide (((11,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((11,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry109 case7BEntryMem109 (by decide))

theorem case7SourceBlock11RowsPart18 : case7RowsForBlock11Part18.all case7RowOk = true := by
  simp only [case7RowsForBlock11Part18, List.all_cons, List.all_nil, case7SourceBlock11RowsPart18Item0, Bool.true_and]

theorem case7SourceBlock11KeysPart18 :
    case7RowsForBlock11Part18.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock11KeysPart18Item0 rfl)

theorem case7SourceBlock11Rows :
    case7RangeCheck case7ActualBlockRowsOK 11 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock11.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock11RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock11RowsPart0 p hp

theorem case7SourceBlock11Keys :
    case7RangeCheck case7ActualBlockKeysOK 11 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock11KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock11KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
