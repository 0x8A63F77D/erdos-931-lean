module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock15Enum :
    case7RangeCheck case7RowBlockCheck 15 1 = true :=
  case7BoundedRows_check 15 (by decide +kernel)

private theorem case7SourceBlock15RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry11.2))) && (((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry68.2)))) = true := by decide +kernel

theorem case7SourceBlock15RowsPart0Item0 : case7RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock15KeysPart0Item0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock15RowsPart0Item1 : case7RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock15KeysPart0Item1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock15RowsPart0Item2 : case7RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock15KeysPart0Item2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock15RowsPart0Item3 : case7RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock15KeysPart0Item3 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock15RowsPart0 : case7RowsForBlock15Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock15Part0, List.all_cons, List.all_nil, case7SourceBlock15RowsPart0Item0, case7SourceBlock15RowsPart0Item1, case7SourceBlock15RowsPart0Item2, case7SourceBlock15RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock15KeysPart0 :
    case7RowsForBlock15Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock15KeysPart0Item0 (case7BoolAndTrue case7SourceBlock15KeysPart0Item1 (case7BoolAndTrue case7SourceBlock15KeysPart0Item2 (case7BoolAndTrue case7SourceBlock15KeysPart0Item3 rfl))))

theorem case7SourceBlock15RowsPart1Item0 : case7RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock15KeysPart1Item0 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock15RowsPart1Item1 : case7RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock15KeysPart1Item1 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock15RowsPart1Item2 : case7RowOk ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock15KeysPart1Item2 : decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock15RowsPart1Item3 : case7RowOk ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock15KeysPart1Item3 : decide (((15,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock15RowsPart1 : case7RowsForBlock15Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock15Part1, List.all_cons, List.all_nil, case7SourceBlock15RowsPart1Item0, case7SourceBlock15RowsPart1Item1, case7SourceBlock15RowsPart1Item2, case7SourceBlock15RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock15KeysPart1 :
    case7RowsForBlock15Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock15KeysPart1Item0 (case7BoolAndTrue case7SourceBlock15KeysPart1Item1 (case7BoolAndTrue case7SourceBlock15KeysPart1Item2 (case7BoolAndTrue case7SourceBlock15KeysPart1Item3 rfl))))

private theorem case7SourceBlock15RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry82.2))) && (((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry73.2)) && ((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry75.2)))) = true := by decide +kernel

theorem case7SourceBlock15RowsPart2Item0 : case7RowOk ((15,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock15KeysPart2Item0 : decide (((15,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock15RowsPart2Item1 : case7RowOk ((15,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock15KeysPart2Item1 : decide (((15,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock15RowsPart2Item2 : case7RowOk ((15,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock15KeysPart2Item2 : decide (((15,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock15RowsPart2Item3 : case7RowOk ((15,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock15KeysPart2Item3 : decide (((15,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock15RowsPart2 : case7RowsForBlock15Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock15Part2, List.all_cons, List.all_nil, case7SourceBlock15RowsPart2Item0, case7SourceBlock15RowsPart2Item1, case7SourceBlock15RowsPart2Item2, case7SourceBlock15RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock15KeysPart2 :
    case7RowsForBlock15Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock15KeysPart2Item0 (case7BoolAndTrue case7SourceBlock15KeysPart2Item1 (case7BoolAndTrue case7SourceBlock15KeysPart2Item2 (case7BoolAndTrue case7SourceBlock15KeysPart2Item3 rfl))))

theorem case7SourceBlock15RowsPart3Item0 : case7RowOk ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock15KeysPart3Item0 : decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock15RowsPart3Item1 : case7RowOk ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock15KeysPart3Item1 : decide (((15,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock15RowsPart3Item2 : case7RowOk ((15,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock15KeysPart3Item2 : decide (((15,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock15RowsPart3Item3 : case7RowOk ((15,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock15KeysPart3Item3 : decide (((15,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock15RowsPart3 : case7RowsForBlock15Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock15Part3, List.all_cons, List.all_nil, case7SourceBlock15RowsPart3Item0, case7SourceBlock15RowsPart3Item1, case7SourceBlock15RowsPart3Item2, case7SourceBlock15RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock15KeysPart3 :
    case7RowsForBlock15Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock15KeysPart3Item0 (case7BoolAndTrue case7SourceBlock15KeysPart3Item1 (case7BoolAndTrue case7SourceBlock15KeysPart3Item2 (case7BoolAndTrue case7SourceBlock15KeysPart3Item3 rfl))))

private theorem case7SourceBlock15RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry83.2)) && ((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry78.2))) && (((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry84.2)) && ((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry85.2)))) = true := by decide +kernel

theorem case7SourceBlock15RowsPart4Item0 : case7RowOk ((15,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock15KeysPart4Item0 : decide (((15,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock15RowsPart4Item1 : case7RowOk ((15,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock15KeysPart4Item1 : decide (((15,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock15RowsPart4Item2 : case7RowOk ((15,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock15KeysPart4Item2 : decide (((15,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock15RowsPart4Item3 : case7RowOk ((15,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock15KeysPart4Item3 : decide (((15,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock15RowsPart4 : case7RowsForBlock15Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock15Part4, List.all_cons, List.all_nil, case7SourceBlock15RowsPart4Item0, case7SourceBlock15RowsPart4Item1, case7SourceBlock15RowsPart4Item2, case7SourceBlock15RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock15KeysPart4 :
    case7RowsForBlock15Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock15KeysPart4Item0 (case7BoolAndTrue case7SourceBlock15KeysPart4Item1 (case7BoolAndTrue case7SourceBlock15KeysPart4Item2 (case7BoolAndTrue case7SourceBlock15KeysPart4Item3 rfl))))

theorem case7SourceBlock15RowsPart5Item0 : case7RowOk ((15,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock15KeysPart5Item0 : decide (((15,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock15RowsPart5Item1 : case7RowOk ((15,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock15KeysPart5Item1 : decide (((15,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock15RowsPart5Item2 : case7RowOk ((15,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock15KeysPart5Item2 : decide (((15,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock15RowsPart5Item3 : case7RowOk ((15,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock15KeysPart5Item3 : decide (((15,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock15RowsPart5 : case7RowsForBlock15Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock15Part5, List.all_cons, List.all_nil, case7SourceBlock15RowsPart5Item0, case7SourceBlock15RowsPart5Item1, case7SourceBlock15RowsPart5Item2, case7SourceBlock15RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock15KeysPart5 :
    case7RowsForBlock15Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock15KeysPart5Item0 (case7BoolAndTrue case7SourceBlock15KeysPart5Item1 (case7BoolAndTrue case7SourceBlock15KeysPart5Item2 (case7BoolAndTrue case7SourceBlock15KeysPart5Item3 rfl))))

private theorem case7SourceBlock15RowsPart6Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry93.2)) && ((sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 15) case7BEntry95.2))) = true := by decide +kernel

theorem case7SourceBlock15RowsPart6Item0 : case7RowOk ((15,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart6Item0_batch).1).1)
theorem case7SourceBlock15KeysPart6Item0 : decide (((15,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock15RowsPart6Item1 : case7RowOk ((15,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart6Item0_batch).1).2)
theorem case7SourceBlock15KeysPart6Item1 : decide (((15,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock15RowsPart6Item2 : case7RowOk ((15,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart6Item0_batch).2).1)
theorem case7SourceBlock15KeysPart6Item2 : decide (((15,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock15RowsPart6Item3 : case7RowOk ((15,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((15,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock15RowsPart6Item0_batch).2).2)
theorem case7SourceBlock15KeysPart6Item3 : decide (((15,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((15,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock15RowsPart6 : case7RowsForBlock15Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock15Part6, List.all_cons, List.all_nil, case7SourceBlock15RowsPart6Item0, case7SourceBlock15RowsPart6Item1, case7SourceBlock15RowsPart6Item2, case7SourceBlock15RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock15KeysPart6 :
    case7RowsForBlock15Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((15,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock15KeysPart6Item0 (case7BoolAndTrue case7SourceBlock15KeysPart6Item1 (case7BoolAndTrue case7SourceBlock15KeysPart6Item2 (case7BoolAndTrue case7SourceBlock15KeysPart6Item3 rfl))))

theorem case7SourceBlock15Rows :
    case7RangeCheck case7ActualBlockRowsOK 15 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock15.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock15RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock15RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock15RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock15RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock15RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock15RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock15RowsPart0 p hp

theorem case7SourceBlock15Keys :
    case7RangeCheck case7ActualBlockKeysOK 15 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock15.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock15KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock15KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock15KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock15KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock15KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock15KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock15KeysPart0 p hp


theorem case7SourceBlock16Enum :
    case7RangeCheck case7RowBlockCheck 16 1 = true :=
  case7BoundedRows_check 16 (by decide +kernel)

private theorem case7SourceBlock16RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry65.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry67.2))) && (((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry69.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry70.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry71.2)))) = true := by decide +kernel

theorem case7SourceBlock16RowsPart0Item0 : case7RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock16KeysPart0Item0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock16RowsPart0Item1 : case7RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock16KeysPart0Item1 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock16RowsPart0Item2 : case7RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock16KeysPart0Item2 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock16RowsPart0Item3 : case7RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock16KeysPart0Item3 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock16RowsPart0 : case7RowsForBlock16Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part0, List.all_cons, List.all_nil, case7SourceBlock16RowsPart0Item0, case7SourceBlock16RowsPart0Item1, case7SourceBlock16RowsPart0Item2, case7SourceBlock16RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart0 :
    case7RowsForBlock16Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart0Item0 (case7BoolAndTrue case7SourceBlock16KeysPart0Item1 (case7BoolAndTrue case7SourceBlock16KeysPart0Item2 (case7BoolAndTrue case7SourceBlock16KeysPart0Item3 rfl))))

theorem case7SourceBlock16RowsPart1Item0 : case7RowOk ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock16KeysPart1Item0 : decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock16RowsPart1Item1 : case7RowOk ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock16KeysPart1Item1 : decide (((16,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock16RowsPart1Item2 : case7RowOk ((16,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock16KeysPart1Item2 : decide (((16,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock16RowsPart1Item3 : case7RowOk ((16,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock16KeysPart1Item3 : decide (((16,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock16RowsPart1 : case7RowsForBlock16Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part1, List.all_cons, List.all_nil, case7SourceBlock16RowsPart1Item0, case7SourceBlock16RowsPart1Item1, case7SourceBlock16RowsPart1Item2, case7SourceBlock16RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart1 :
    case7RowsForBlock16Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart1Item0 (case7BoolAndTrue case7SourceBlock16KeysPart1Item1 (case7BoolAndTrue case7SourceBlock16KeysPart1Item2 (case7BoolAndTrue case7SourceBlock16KeysPart1Item3 rfl))))

private theorem case7SourceBlock16RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry82.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry88.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry73.2))) && (((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry75.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry83.2)))) = true := by decide +kernel

theorem case7SourceBlock16RowsPart2Item0 : case7RowOk ((16,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock16KeysPart2Item0 : decide (((16,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock16RowsPart2Item1 : case7RowOk ((16,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock16KeysPart2Item1 : decide (((16,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock16RowsPart2Item2 : case7RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock16KeysPart2Item2 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock16RowsPart2Item3 : case7RowOk ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock16KeysPart2Item3 : decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock16RowsPart2 : case7RowsForBlock16Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part2, List.all_cons, List.all_nil, case7SourceBlock16RowsPart2Item0, case7SourceBlock16RowsPart2Item1, case7SourceBlock16RowsPart2Item2, case7SourceBlock16RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart2 :
    case7RowsForBlock16Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart2Item0 (case7BoolAndTrue case7SourceBlock16KeysPart2Item1 (case7BoolAndTrue case7SourceBlock16KeysPart2Item2 (case7BoolAndTrue case7SourceBlock16KeysPart2Item3 rfl))))

theorem case7SourceBlock16RowsPart3Item0 : case7RowOk ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock16KeysPart3Item0 : decide (((16,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock16RowsPart3Item1 : case7RowOk ((16,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock16KeysPart3Item1 : decide (((16,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock16RowsPart3Item2 : case7RowOk ((16,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock16KeysPart3Item2 : decide (((16,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock16RowsPart3Item3 : case7RowOk ((16,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock16KeysPart3Item3 : decide (((16,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock16RowsPart3 : case7RowsForBlock16Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part3, List.all_cons, List.all_nil, case7SourceBlock16RowsPart3Item0, case7SourceBlock16RowsPart3Item1, case7SourceBlock16RowsPart3Item2, case7SourceBlock16RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart3 :
    case7RowsForBlock16Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart3Item0 (case7BoolAndTrue case7SourceBlock16KeysPart3Item1 (case7BoolAndTrue case7SourceBlock16KeysPart3Item2 (case7BoolAndTrue case7SourceBlock16KeysPart3Item3 rfl))))

private theorem case7SourceBlock16RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry89.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry77.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry78.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry79.2))) && (((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry84.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry90.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry85.2)))) = true := by decide +kernel

theorem case7SourceBlock16RowsPart4Item0 : case7RowOk ((16,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock16KeysPart4Item0 : decide (((16,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock16RowsPart4Item1 : case7RowOk ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock16KeysPart4Item1 : decide (((16,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock16RowsPart4Item2 : case7RowOk ((16,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock16KeysPart4Item2 : decide (((16,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock16RowsPart4Item3 : case7RowOk ((16,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock16KeysPart4Item3 : decide (((16,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock16RowsPart4 : case7RowsForBlock16Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part4, List.all_cons, List.all_nil, case7SourceBlock16RowsPart4Item0, case7SourceBlock16RowsPart4Item1, case7SourceBlock16RowsPart4Item2, case7SourceBlock16RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart4 :
    case7RowsForBlock16Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart4Item0 (case7BoolAndTrue case7SourceBlock16KeysPart4Item1 (case7BoolAndTrue case7SourceBlock16KeysPart4Item2 (case7BoolAndTrue case7SourceBlock16KeysPart4Item3 rfl))))

theorem case7SourceBlock16RowsPart5Item0 : case7RowOk ((16,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock16KeysPart5Item0 : decide (((16,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock16RowsPart5Item1 : case7RowOk ((16,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock16KeysPart5Item1 : decide (((16,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock16RowsPart5Item2 : case7RowOk ((16,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock16KeysPart5Item2 : decide (((16,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock16RowsPart5Item3 : case7RowOk ((16,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock16KeysPart5Item3 : decide (((16,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock16RowsPart5 : case7RowsForBlock16Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part5, List.all_cons, List.all_nil, case7SourceBlock16RowsPart5Item0, case7SourceBlock16RowsPart5Item1, case7SourceBlock16RowsPart5Item2, case7SourceBlock16RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart5 :
    case7RowsForBlock16Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart5Item0 (case7BoolAndTrue case7SourceBlock16KeysPart5Item1 (case7BoolAndTrue case7SourceBlock16KeysPart5Item2 (case7BoolAndTrue case7SourceBlock16KeysPart5Item3 rfl))))

private theorem case7SourceBlock16RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry91.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry92.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry93.2))) && (((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry103.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry104.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry95.2)))) = true := by decide +kernel

theorem case7SourceBlock16RowsPart6Item0 : case7RowOk ((16,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock16KeysPart6Item0 : decide (((16,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock16RowsPart6Item1 : case7RowOk ((16,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock16KeysPart6Item1 : decide (((16,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock16RowsPart6Item2 : case7RowOk ((16,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock16KeysPart6Item2 : decide (((16,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock16RowsPart6Item3 : case7RowOk ((16,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock16KeysPart6Item3 : decide (((16,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock16RowsPart6 : case7RowsForBlock16Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part6, List.all_cons, List.all_nil, case7SourceBlock16RowsPart6Item0, case7SourceBlock16RowsPart6Item1, case7SourceBlock16RowsPart6Item2, case7SourceBlock16RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart6 :
    case7RowsForBlock16Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart6Item0 (case7BoolAndTrue case7SourceBlock16KeysPart6Item1 (case7BoolAndTrue case7SourceBlock16KeysPart6Item2 (case7BoolAndTrue case7SourceBlock16KeysPart6Item3 rfl))))

theorem case7SourceBlock16RowsPart7Item0 : case7RowOk ((16,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock16KeysPart7Item0 : decide (((16,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock16RowsPart7Item1 : case7RowOk ((16,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock16KeysPart7Item1 : decide (((16,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock16RowsPart7Item2 : case7RowOk ((16,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock16KeysPart7Item2 : decide (((16,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry104 case7BEntryMem104 (by decide))

theorem case7SourceBlock16RowsPart7Item3 : case7RowOk ((16,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock16KeysPart7Item3 : decide (((16,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock16RowsPart7 : case7RowsForBlock16Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part7, List.all_cons, List.all_nil, case7SourceBlock16RowsPart7Item0, case7SourceBlock16RowsPart7Item1, case7SourceBlock16RowsPart7Item2, case7SourceBlock16RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart7 :
    case7RowsForBlock16Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart7Item0 (case7BoolAndTrue case7SourceBlock16KeysPart7Item1 (case7BoolAndTrue case7SourceBlock16KeysPart7Item2 (case7BoolAndTrue case7SourceBlock16KeysPart7Item3 rfl))))

private theorem case7SourceBlock16RowsPart8Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry105.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry106.2)) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry107.2) && ((sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry123.2) && (sparseRow (case7LookupBlock case7BlockCache 16) case7BEntry81.2)))) = true := by decide +kernel

theorem case7SourceBlock16RowsPart8Item0 : case7RowOk ((16,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart8Item0_batch).1).1)
theorem case7SourceBlock16KeysPart8Item0 : decide (((16,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock16RowsPart8Item1 : case7RowOk ((16,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart8Item0_batch).1).2)
theorem case7SourceBlock16KeysPart8Item1 : decide (((16,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry106 case7BEntryMem106 (by decide))

theorem case7SourceBlock16RowsPart8Item2 : case7RowOk ((16,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart8Item0_batch).2).1)
theorem case7SourceBlock16KeysPart8Item2 : decide (((16,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry107 case7BEntryMem107 (by decide))

theorem case7SourceBlock16RowsPart8Item3 : case7RowOk ((16,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock16KeysPart8Item3 : decide (((16,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock16RowsPart8 : case7RowsForBlock16Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part8, List.all_cons, List.all_nil, case7SourceBlock16RowsPart8Item0, case7SourceBlock16RowsPart8Item1, case7SourceBlock16RowsPart8Item2, case7SourceBlock16RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock16KeysPart8 :
    case7RowsForBlock16Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((16,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart8Item0 (case7BoolAndTrue case7SourceBlock16KeysPart8Item1 (case7BoolAndTrue case7SourceBlock16KeysPart8Item2 (case7BoolAndTrue case7SourceBlock16KeysPart8Item3 rfl))))

theorem case7SourceBlock16RowsPart9Item0 : case7RowOk ((16,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((16,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock16RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock16KeysPart9Item0 : decide (((16,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((16,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock16RowsPart9 : case7RowsForBlock16Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock16Part9, List.all_cons, List.all_nil, case7SourceBlock16RowsPart9Item0, Bool.true_and]

theorem case7SourceBlock16KeysPart9 :
    case7RowsForBlock16Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock16KeysPart9Item0 rfl)

theorem case7SourceBlock16Rows :
    case7RangeCheck case7ActualBlockRowsOK 16 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock16.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock16RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock16RowsPart0 p hp

theorem case7SourceBlock16Keys :
    case7RangeCheck case7ActualBlockKeysOK 16 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock16.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock16KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock16KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
