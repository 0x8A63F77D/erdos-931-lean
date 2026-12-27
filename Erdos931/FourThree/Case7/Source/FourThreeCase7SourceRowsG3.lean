module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock4Enum :
    case7RangeCheck case7RowBlockCheck 4 1 = true :=
  case7BoundedRows_check 4 (by decide +kernel)

private theorem case7SourceBlock4RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry11.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry68.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart0Item0 : case7RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart0Item0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock4RowsPart0Item1 : case7RowOk ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart0Item1 : decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock4RowsPart0Item2 : case7RowOk ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart0Item2 : decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock4RowsPart0Item3 : case7RowOk ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart0Item3 : decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock4RowsPart0 : case7RowsForBlock4Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part0, List.all_cons, List.all_nil, case7SourceBlock4RowsPart0Item0, case7SourceBlock4RowsPart0Item1, case7SourceBlock4RowsPart0Item2, case7SourceBlock4RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart0 :
    case7RowsForBlock4Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart0Item0 (case7BoolAndTrue case7SourceBlock4KeysPart0Item1 (case7BoolAndTrue case7SourceBlock4KeysPart0Item2 (case7BoolAndTrue case7SourceBlock4KeysPart0Item3 rfl))))

theorem case7SourceBlock4RowsPart1Item0 : case7RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart1Item0 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock4RowsPart1Item1 : case7RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart1Item1 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock4RowsPart1Item2 : case7RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart1Item2 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock4RowsPart1Item3 : case7RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart1Item3 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock4RowsPart1 : case7RowsForBlock4Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part1, List.all_cons, List.all_nil, case7SourceBlock4RowsPart1Item0, case7SourceBlock4RowsPart1Item1, case7SourceBlock4RowsPart1Item2, case7SourceBlock4RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart1 :
    case7RowsForBlock4Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart1Item0 (case7BoolAndTrue case7SourceBlock4KeysPart1Item1 (case7BoolAndTrue case7SourceBlock4KeysPart1Item2 (case7BoolAndTrue case7SourceBlock4KeysPart1Item3 rfl))))

private theorem case7SourceBlock4RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry82.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry88.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry98.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry110.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart2Item0 : case7RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart2Item0 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock4RowsPart2Item1 : case7RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart2Item1 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock4RowsPart2Item2 : case7RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart2Item2 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock4RowsPart2Item3 : case7RowOk ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart2Item3 : decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock4RowsPart2 : case7RowsForBlock4Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part2, List.all_cons, List.all_nil, case7SourceBlock4RowsPart2Item0, case7SourceBlock4RowsPart2Item1, case7SourceBlock4RowsPart2Item2, case7SourceBlock4RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart2 :
    case7RowsForBlock4Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart2Item0 (case7BoolAndTrue case7SourceBlock4KeysPart2Item1 (case7BoolAndTrue case7SourceBlock4KeysPart2Item2 (case7BoolAndTrue case7SourceBlock4KeysPart2Item3 rfl))))

theorem case7SourceBlock4RowsPart3Item0 : case7RowOk ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart3Item0 : decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock4RowsPart3Item1 : case7RowOk ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart3Item1 : decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry98 case7BEntryMem98 (by decide))

theorem case7SourceBlock4RowsPart3Item2 : case7RowOk ((4,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry110 case7BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart3Item2 : decide (((4,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry110 case7BEntryMem110 (by decide))

theorem case7SourceBlock4RowsPart3Item3 : case7RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart3Item3 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock4RowsPart3 : case7RowsForBlock4Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part3, List.all_cons, List.all_nil, case7SourceBlock4RowsPart3Item0, case7SourceBlock4RowsPart3Item1, case7SourceBlock4RowsPart3Item2, case7SourceBlock4RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart3 :
    case7RowsForBlock4Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart3Item0 (case7BoolAndTrue case7SourceBlock4KeysPart3Item1 (case7BoolAndTrue case7SourceBlock4KeysPart3Item2 (case7BoolAndTrue case7SourceBlock4KeysPart3Item3 rfl))))

private theorem case7SourceBlock4RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry74.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry76.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry83.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry89.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry99.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry111.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart4Item0 : case7RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart4Item0 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock4RowsPart4Item1 : case7RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart4Item1 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock4RowsPart4Item2 : case7RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart4Item2 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock4RowsPart4Item3 : case7RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart4Item3 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock4RowsPart4 : case7RowsForBlock4Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part4, List.all_cons, List.all_nil, case7SourceBlock4RowsPart4Item0, case7SourceBlock4RowsPart4Item1, case7SourceBlock4RowsPart4Item2, case7SourceBlock4RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart4 :
    case7RowsForBlock4Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart4Item0 (case7BoolAndTrue case7SourceBlock4KeysPart4Item1 (case7BoolAndTrue case7SourceBlock4KeysPart4Item2 (case7BoolAndTrue case7SourceBlock4KeysPart4Item3 rfl))))

theorem case7SourceBlock4RowsPart5Item0 : case7RowOk ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart5Item0 : decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock4RowsPart5Item1 : case7RowOk ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart5Item1 : decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock4RowsPart5Item2 : case7RowOk ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart5Item2 : decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry99 case7BEntryMem99 (by decide))

theorem case7SourceBlock4RowsPart5Item3 : case7RowOk ((4,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry111 case7BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart5Item3 : decide (((4,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry111 case7BEntryMem111 (by decide))

theorem case7SourceBlock4RowsPart5 : case7RowsForBlock4Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part5, List.all_cons, List.all_nil, case7SourceBlock4RowsPart5Item0, case7SourceBlock4RowsPart5Item1, case7SourceBlock4RowsPart5Item2, case7SourceBlock4RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart5 :
    case7RowsForBlock4Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart5Item0 (case7BoolAndTrue case7SourceBlock4KeysPart5Item1 (case7BoolAndTrue case7SourceBlock4KeysPart5Item2 (case7BoolAndTrue case7SourceBlock4KeysPart5Item3 rfl))))

private theorem case7SourceBlock4RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry78.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry84.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry90.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry100.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry112.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry80.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart6Item0 : case7RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart6Item0 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock4RowsPart6Item1 : case7RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart6Item1 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock4RowsPart6Item2 : case7RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart6Item2 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock4RowsPart6Item3 : case7RowOk ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart6Item3 : decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock4RowsPart6 : case7RowsForBlock4Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part6, List.all_cons, List.all_nil, case7SourceBlock4RowsPart6Item0, case7SourceBlock4RowsPart6Item1, case7SourceBlock4RowsPart6Item2, case7SourceBlock4RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart6 :
    case7RowsForBlock4Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart6Item0 (case7BoolAndTrue case7SourceBlock4KeysPart6Item1 (case7BoolAndTrue case7SourceBlock4KeysPart6Item2 (case7BoolAndTrue case7SourceBlock4KeysPart6Item3 rfl))))

theorem case7SourceBlock4RowsPart7Item0 : case7RowOk ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart7Item0 : decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock4RowsPart7Item1 : case7RowOk ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart7Item1 : decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry100 case7BEntryMem100 (by decide))

theorem case7SourceBlock4RowsPart7Item2 : case7RowOk ((4,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry112 case7BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart7Item2 : decide (((4,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry112 case7BEntryMem112 (by decide))

theorem case7SourceBlock4RowsPart7Item3 : case7RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart7Item3 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock4RowsPart7 : case7RowsForBlock4Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part7, List.all_cons, List.all_nil, case7SourceBlock4RowsPart7Item0, case7SourceBlock4RowsPart7Item1, case7SourceBlock4RowsPart7Item2, case7SourceBlock4RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart7 :
    case7RowsForBlock4Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart7Item0 (case7BoolAndTrue case7SourceBlock4KeysPart7Item1 (case7BoolAndTrue case7SourceBlock4KeysPart7Item2 (case7BoolAndTrue case7SourceBlock4KeysPart7Item3 rfl))))

private theorem case7SourceBlock4RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry85.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry91.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry101.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry113.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry92.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry102.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry114.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry115.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart8Item0 : case7RowOk ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart8Item0 : decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock4RowsPart8Item1 : case7RowOk ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart8Item1 : decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock4RowsPart8Item2 : case7RowOk ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart8Item2 : decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry101 case7BEntryMem101 (by decide))

theorem case7SourceBlock4RowsPart8Item3 : case7RowOk ((4,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry113 case7BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart8Item3 : decide (((4,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry113 case7BEntryMem113 (by decide))

theorem case7SourceBlock4RowsPart8 : case7RowsForBlock4Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part8, List.all_cons, List.all_nil, case7SourceBlock4RowsPart8Item0, case7SourceBlock4RowsPart8Item1, case7SourceBlock4RowsPart8Item2, case7SourceBlock4RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart8 :
    case7RowsForBlock4Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart8Item0 (case7BoolAndTrue case7SourceBlock4KeysPart8Item1 (case7BoolAndTrue case7SourceBlock4KeysPart8Item2 (case7BoolAndTrue case7SourceBlock4KeysPart8Item3 rfl))))

theorem case7SourceBlock4RowsPart9Item0 : case7RowOk ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart9Item0 : decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock4RowsPart9Item1 : case7RowOk ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart9Item1 : decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry102 case7BEntryMem102 (by decide))

theorem case7SourceBlock4RowsPart9Item2 : case7RowOk ((4,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry114 case7BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart9Item2 : decide (((4,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry114 case7BEntryMem114 (by decide))

theorem case7SourceBlock4RowsPart9Item3 : case7RowOk ((4,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry115 case7BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart9Item3 : decide (((4,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry115 case7BEntryMem115 (by decide))

theorem case7SourceBlock4RowsPart9 : case7RowsForBlock4Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part9, List.all_cons, List.all_nil, case7SourceBlock4RowsPart9Item0, case7SourceBlock4RowsPart9Item1, case7SourceBlock4RowsPart9Item2, case7SourceBlock4RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart9 :
    case7RowsForBlock4Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart9Item0 (case7BoolAndTrue case7SourceBlock4KeysPart9Item1 (case7BoolAndTrue case7SourceBlock4KeysPart9Item2 (case7BoolAndTrue case7SourceBlock4KeysPart9Item3 rfl))))

private theorem case7SourceBlock4RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry93.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry103.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry104.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry116.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry117.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry95.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart10Item0 : case7RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart10Item0 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock4RowsPart10Item1 : case7RowOk ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart10Item1 : decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock4RowsPart10Item2 : case7RowOk ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart10Item2 : decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock4RowsPart10Item3 : case7RowOk ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart10Item3 : decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock4RowsPart10 : case7RowsForBlock4Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part10, List.all_cons, List.all_nil, case7SourceBlock4RowsPart10Item0, case7SourceBlock4RowsPart10Item1, case7SourceBlock4RowsPart10Item2, case7SourceBlock4RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart10 :
    case7RowsForBlock4Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart10Item0 (case7BoolAndTrue case7SourceBlock4KeysPart10Item1 (case7BoolAndTrue case7SourceBlock4KeysPart10Item2 (case7BoolAndTrue case7SourceBlock4KeysPart10Item3 rfl))))

theorem case7SourceBlock4RowsPart11Item0 : case7RowOk ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart11Item0 : decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104 (by decide))

theorem case7SourceBlock4RowsPart11Item1 : case7RowOk ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart11Item1 : decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry116 case7BEntryMem116 (by decide))

theorem case7SourceBlock4RowsPart11Item2 : case7RowOk ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart11Item2 : decide (((4,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry117 case7BEntryMem117 (by decide))

theorem case7SourceBlock4RowsPart11Item3 : case7RowOk ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart11Item3 : decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock4RowsPart11 : case7RowsForBlock4Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part11, List.all_cons, List.all_nil, case7SourceBlock4RowsPart11Item0, case7SourceBlock4RowsPart11Item1, case7SourceBlock4RowsPart11Item2, case7SourceBlock4RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart11 :
    case7RowsForBlock4Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart11Item0 (case7BoolAndTrue case7SourceBlock4KeysPart11Item1 (case7BoolAndTrue case7SourceBlock4KeysPart11Item2 (case7BoolAndTrue case7SourceBlock4KeysPart11Item3 rfl))))

private theorem case7SourceBlock4RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry105.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry106.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry118.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry119.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry107.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry120.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry121.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry122.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart12Item0 : case7RowOk ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart12Item0 : decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock4RowsPart12Item1 : case7RowOk ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart12Item1 : decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106 (by decide))

theorem case7SourceBlock4RowsPart12Item2 : case7RowOk ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart12Item2 : decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry118 case7BEntryMem118 (by decide))

theorem case7SourceBlock4RowsPart12Item3 : case7RowOk ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart12Item3 : decide (((4,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry119 case7BEntryMem119 (by decide))

theorem case7SourceBlock4RowsPart12 : case7RowsForBlock4Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part12, List.all_cons, List.all_nil, case7SourceBlock4RowsPart12Item0, case7SourceBlock4RowsPart12Item1, case7SourceBlock4RowsPart12Item2, case7SourceBlock4RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart12 :
    case7RowsForBlock4Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart12Item0 (case7BoolAndTrue case7SourceBlock4KeysPart12Item1 (case7BoolAndTrue case7SourceBlock4KeysPart12Item2 (case7BoolAndTrue case7SourceBlock4KeysPart12Item3 rfl))))

theorem case7SourceBlock4RowsPart13Item0 : case7RowOk ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart13Item0 : decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107 (by decide))

theorem case7SourceBlock4RowsPart13Item1 : case7RowOk ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart13Item1 : decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry120 case7BEntryMem120 (by decide))

theorem case7SourceBlock4RowsPart13Item2 : case7RowOk ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart13Item2 : decide (((4,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry121 case7BEntryMem121 (by decide))

theorem case7SourceBlock4RowsPart13Item3 : case7RowOk ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart13Item3 : decide (((4,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry122 case7BEntryMem122 (by decide))

theorem case7SourceBlock4RowsPart13 : case7RowsForBlock4Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part13, List.all_cons, List.all_nil, case7SourceBlock4RowsPart13Item0, case7SourceBlock4RowsPart13Item1, case7SourceBlock4RowsPart13Item2, case7SourceBlock4RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart13 :
    case7RowsForBlock4Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart13Item0 (case7BoolAndTrue case7SourceBlock4KeysPart13Item1 (case7BoolAndTrue case7SourceBlock4KeysPart13Item2 (case7BoolAndTrue case7SourceBlock4KeysPart13Item3 rfl))))

private theorem case7SourceBlock4RowsPart14Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry123.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry124.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry125.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry126.2))) && (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry81.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry87.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry96.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry108.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart14Item0 : case7RowOk ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).1).1).1)
theorem case7SourceBlock4KeysPart14Item0 : decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock4RowsPart14Item1 : case7RowOk ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).1).1).2)
theorem case7SourceBlock4KeysPart14Item1 : decide (((4,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry124 case7BEntryMem124 (by decide))

theorem case7SourceBlock4RowsPart14Item2 : case7RowOk ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).1).2).1)
theorem case7SourceBlock4KeysPart14Item2 : decide (((4,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry125 case7BEntryMem125 (by decide))

theorem case7SourceBlock4RowsPart14Item3 : case7RowOk ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).1).2).2)
theorem case7SourceBlock4KeysPart14Item3 : decide (((4,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry126 case7BEntryMem126 (by decide))

theorem case7SourceBlock4RowsPart14 : case7RowsForBlock4Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part14, List.all_cons, List.all_nil, case7SourceBlock4RowsPart14Item0, case7SourceBlock4RowsPart14Item1, case7SourceBlock4RowsPart14Item2, case7SourceBlock4RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart14 :
    case7RowsForBlock4Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart14Item0 (case7BoolAndTrue case7SourceBlock4KeysPart14Item1 (case7BoolAndTrue case7SourceBlock4KeysPart14Item2 (case7BoolAndTrue case7SourceBlock4KeysPart14Item3 rfl))))

theorem case7SourceBlock4RowsPart15Item0 : case7RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).2).1).1)
theorem case7SourceBlock4KeysPart15Item0 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock4RowsPart15Item1 : case7RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).2).1).2)
theorem case7SourceBlock4KeysPart15Item1 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87 (by decide))

theorem case7SourceBlock4RowsPart15Item2 : case7RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart15Item2 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry96 case7BEntryMem96 (by decide))

theorem case7SourceBlock4RowsPart15Item3 : case7RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry108 case7BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart14Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart15Item3 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry108 case7BEntryMem108 (by decide))

theorem case7SourceBlock4RowsPart15 : case7RowsForBlock4Part15.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part15, List.all_cons, List.all_nil, case7SourceBlock4RowsPart15Item0, case7SourceBlock4RowsPart15Item1, case7SourceBlock4RowsPart15Item2, case7SourceBlock4RowsPart15Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart15 :
    case7RowsForBlock4Part15.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart15Item0 (case7BoolAndTrue case7SourceBlock4KeysPart15Item1 (case7BoolAndTrue case7SourceBlock4KeysPart15Item2 (case7BoolAndTrue case7SourceBlock4KeysPart15Item3 rfl))))

private theorem case7SourceBlock4RowsPart16Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry127.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry97.2)) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry109.2) && ((sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry128.2) && (sparseRow (case7LookupBlock case7BlockCache 4) case7BEntry129.2)))) = true := by decide +kernel

theorem case7SourceBlock4RowsPart16Item0 : case7RowOk ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry127 case7BEntryMem127
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart16Item0_batch).1).1)
theorem case7SourceBlock4KeysPart16Item0 : decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry127 case7BEntryMem127 (by decide))

theorem case7SourceBlock4RowsPart16Item1 : case7RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart16Item0_batch).1).2)
theorem case7SourceBlock4KeysPart16Item1 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry97 case7BEntryMem97 (by decide))

theorem case7SourceBlock4RowsPart16Item2 : case7RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry109 case7BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart16Item0_batch).2).1)
theorem case7SourceBlock4KeysPart16Item2 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry109 case7BEntryMem109 (by decide))

theorem case7SourceBlock4RowsPart16Item3 : case7RowOk ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry128 case7BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart16Item0_batch).2).2).1)
theorem case7SourceBlock4KeysPart16Item3 : decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry128 case7BEntryMem128 (by decide))

theorem case7SourceBlock4RowsPart16 : case7RowsForBlock4Part16.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part16, List.all_cons, List.all_nil, case7SourceBlock4RowsPart16Item0, case7SourceBlock4RowsPart16Item1, case7SourceBlock4RowsPart16Item2, case7SourceBlock4RowsPart16Item3, Bool.true_and]

theorem case7SourceBlock4KeysPart16 :
    case7RowsForBlock4Part16.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart16Item0 (case7BoolAndTrue case7SourceBlock4KeysPart16Item1 (case7BoolAndTrue case7SourceBlock4KeysPart16Item2 (case7BoolAndTrue case7SourceBlock4KeysPart16Item3 rfl))))

theorem case7SourceBlock4RowsPart17Item0 : case7RowOk ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry129 case7BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock4RowsPart16Item0_batch).2).2).2)
theorem case7SourceBlock4KeysPart17Item0 : decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry129 case7BEntryMem129 (by decide))

theorem case7SourceBlock4RowsPart17 : case7RowsForBlock4Part17.all case7RowOk = true := by
  simp only [case7RowsForBlock4Part17, List.all_cons, List.all_nil, case7SourceBlock4RowsPart17Item0, Bool.true_and]

theorem case7SourceBlock4KeysPart17 :
    case7RowsForBlock4Part17.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock4KeysPart17Item0 rfl)

theorem case7SourceBlock4Rows :
    case7RangeCheck case7ActualBlockRowsOK 4 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock4.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock4RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock4RowsPart0 p hp

theorem case7SourceBlock4Keys :
    case7RangeCheck case7ActualBlockKeysOK 4 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock4KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock4KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
