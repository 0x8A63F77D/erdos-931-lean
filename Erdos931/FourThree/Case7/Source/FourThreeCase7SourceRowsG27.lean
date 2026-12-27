module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock87Enum :
    case7RangeCheck case7RowBlockCheck 87 1 = true :=
  case7BoundedRows_check 87 (by decide +kernel)

private theorem case7SourceBlock87RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry171.2))) && (((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry228.2)))) = true := by decide +kernel

theorem case7SourceBlock87RowsPart0Item0 : case7RowOk ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock87KeysPart0Item0 : decide (((87,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock87RowsPart0Item1 : case7RowOk ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock87KeysPart0Item1 : decide (((87,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock87RowsPart0Item2 : case7RowOk ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock87KeysPart0Item2 : decide (((87,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock87RowsPart0Item3 : case7RowOk ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock87KeysPart0Item3 : decide (((87,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock87RowsPart0 : case7RowsForBlock87Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock87Part0, List.all_cons, List.all_nil, case7SourceBlock87RowsPart0Item0, case7SourceBlock87RowsPart0Item1, case7SourceBlock87RowsPart0Item2, case7SourceBlock87RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock87KeysPart0 :
    case7RowsForBlock87Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock87KeysPart0Item0 (case7BoolAndTrue case7SourceBlock87KeysPart0Item1 (case7BoolAndTrue case7SourceBlock87KeysPart0Item2 (case7BoolAndTrue case7SourceBlock87KeysPart0Item3 rfl))))

theorem case7SourceBlock87RowsPart1Item0 : case7RowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock87KeysPart1Item0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock87RowsPart1Item1 : case7RowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock87KeysPart1Item1 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock87RowsPart1Item2 : case7RowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock87KeysPart1Item2 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock87RowsPart1Item3 : case7RowOk ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock87KeysPart1Item3 : decide (((87,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock87RowsPart1 : case7RowsForBlock87Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock87Part1, List.all_cons, List.all_nil, case7SourceBlock87RowsPart1Item0, case7SourceBlock87RowsPart1Item1, case7SourceBlock87RowsPart1Item2, case7SourceBlock87RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock87KeysPart1 :
    case7RowsForBlock87Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock87KeysPart1Item0 (case7BoolAndTrue case7SourceBlock87KeysPart1Item1 (case7BoolAndTrue case7SourceBlock87KeysPart1Item2 (case7BoolAndTrue case7SourceBlock87KeysPart1Item3 rfl))))

private theorem case7SourceBlock87RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry242.2))) && (((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry233.2)) && ((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry235.2)))) = true := by decide +kernel

theorem case7SourceBlock87RowsPart2Item0 : case7RowOk ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock87KeysPart2Item0 : decide (((87,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock87RowsPart2Item1 : case7RowOk ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock87KeysPart2Item1 : decide (((87,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock87RowsPart2Item2 : case7RowOk ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock87KeysPart2Item2 : decide (((87,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock87RowsPart2Item3 : case7RowOk ((87,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock87KeysPart2Item3 : decide (((87,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock87RowsPart2 : case7RowsForBlock87Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock87Part2, List.all_cons, List.all_nil, case7SourceBlock87RowsPart2Item0, case7SourceBlock87RowsPart2Item1, case7SourceBlock87RowsPart2Item2, case7SourceBlock87RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock87KeysPart2 :
    case7RowsForBlock87Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock87KeysPart2Item0 (case7BoolAndTrue case7SourceBlock87KeysPart2Item1 (case7BoolAndTrue case7SourceBlock87KeysPart2Item2 (case7BoolAndTrue case7SourceBlock87KeysPart2Item3 rfl))))

theorem case7SourceBlock87RowsPart3Item0 : case7RowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock87KeysPart3Item0 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock87RowsPart3Item1 : case7RowOk ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock87KeysPart3Item1 : decide (((87,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock87RowsPart3Item2 : case7RowOk ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock87KeysPart3Item2 : decide (((87,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock87RowsPart3Item3 : case7RowOk ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock87KeysPart3Item3 : decide (((87,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock87RowsPart3 : case7RowsForBlock87Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock87Part3, List.all_cons, List.all_nil, case7SourceBlock87RowsPart3Item0, case7SourceBlock87RowsPart3Item1, case7SourceBlock87RowsPart3Item2, case7SourceBlock87RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock87KeysPart3 :
    case7RowsForBlock87Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock87KeysPart3Item0 (case7BoolAndTrue case7SourceBlock87KeysPart3Item1 (case7BoolAndTrue case7SourceBlock87KeysPart3Item2 (case7BoolAndTrue case7SourceBlock87KeysPart3Item3 rfl))))

private theorem case7SourceBlock87RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry243.2)) && ((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry238.2))) && (((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry244.2)) && ((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry245.2)))) = true := by decide +kernel

theorem case7SourceBlock87RowsPart4Item0 : case7RowOk ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock87KeysPart4Item0 : decide (((87,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock87RowsPart4Item1 : case7RowOk ((87,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock87KeysPart4Item1 : decide (((87,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock87RowsPart4Item2 : case7RowOk ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock87KeysPart4Item2 : decide (((87,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock87RowsPart4Item3 : case7RowOk ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock87KeysPart4Item3 : decide (((87,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock87RowsPart4 : case7RowsForBlock87Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock87Part4, List.all_cons, List.all_nil, case7SourceBlock87RowsPart4Item0, case7SourceBlock87RowsPart4Item1, case7SourceBlock87RowsPart4Item2, case7SourceBlock87RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock87KeysPart4 :
    case7RowsForBlock87Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock87KeysPart4Item0 (case7BoolAndTrue case7SourceBlock87KeysPart4Item1 (case7BoolAndTrue case7SourceBlock87KeysPart4Item2 (case7BoolAndTrue case7SourceBlock87KeysPart4Item3 rfl))))

theorem case7SourceBlock87RowsPart5Item0 : case7RowOk ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock87KeysPart5Item0 : decide (((87,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock87RowsPart5Item1 : case7RowOk ((87,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock87KeysPart5Item1 : decide (((87,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock87RowsPart5Item2 : case7RowOk ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock87KeysPart5Item2 : decide (((87,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock87RowsPart5Item3 : case7RowOk ((87,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock87KeysPart5Item3 : decide (((87,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock87RowsPart5 : case7RowsForBlock87Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock87Part5, List.all_cons, List.all_nil, case7SourceBlock87RowsPart5Item0, case7SourceBlock87RowsPart5Item1, case7SourceBlock87RowsPart5Item2, case7SourceBlock87RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock87KeysPart5 :
    case7RowsForBlock87Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock87KeysPart5Item0 (case7BoolAndTrue case7SourceBlock87KeysPart5Item1 (case7BoolAndTrue case7SourceBlock87KeysPart5Item2 (case7BoolAndTrue case7SourceBlock87KeysPart5Item3 rfl))))

private theorem case7SourceBlock87RowsPart6Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry253.2)) && ((sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 87) case7BEntry255.2))) = true := by decide +kernel

theorem case7SourceBlock87RowsPart6Item0 : case7RowOk ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart6Item0_batch).1).1)
theorem case7SourceBlock87KeysPart6Item0 : decide (((87,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock87RowsPart6Item1 : case7RowOk ((87,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart6Item0_batch).1).2)
theorem case7SourceBlock87KeysPart6Item1 : decide (((87,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock87RowsPart6Item2 : case7RowOk ((87,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart6Item0_batch).2).1)
theorem case7SourceBlock87KeysPart6Item2 : decide (((87,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock87RowsPart6Item3 : case7RowOk ((87,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((87,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock87RowsPart6Item0_batch).2).2)
theorem case7SourceBlock87KeysPart6Item3 : decide (((87,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((87,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock87RowsPart6 : case7RowsForBlock87Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock87Part6, List.all_cons, List.all_nil, case7SourceBlock87RowsPart6Item0, case7SourceBlock87RowsPart6Item1, case7SourceBlock87RowsPart6Item2, case7SourceBlock87RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock87KeysPart6 :
    case7RowsForBlock87Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((87,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock87KeysPart6Item0 (case7BoolAndTrue case7SourceBlock87KeysPart6Item1 (case7BoolAndTrue case7SourceBlock87KeysPart6Item2 (case7BoolAndTrue case7SourceBlock87KeysPart6Item3 rfl))))

theorem case7SourceBlock87Rows :
    case7RangeCheck case7ActualBlockRowsOK 87 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock87.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock87 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock87RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock87RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock87RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock87RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock87RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock87RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock87RowsPart0 p hp

theorem case7SourceBlock87Keys :
    case7RangeCheck case7ActualBlockKeysOK 87 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock87.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock87 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock87KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock87KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock87KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock87KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock87KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock87KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock87KeysPart0 p hp


theorem case7SourceBlock88Enum :
    case7RangeCheck case7RowBlockCheck 88 1 = true :=
  case7BoundedRows_check 88 (by decide +kernel)

private theorem case7SourceBlock88RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry231.2)))) = true := by decide +kernel

theorem case7SourceBlock88RowsPart0Item0 : case7RowOk ((88,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock88KeysPart0Item0 : decide (((88,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock88RowsPart0Item1 : case7RowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock88KeysPart0Item1 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock88RowsPart0Item2 : case7RowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock88KeysPart0Item2 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock88RowsPart0Item3 : case7RowOk ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock88KeysPart0Item3 : decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock88RowsPart0 : case7RowsForBlock88Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part0, List.all_cons, List.all_nil, case7SourceBlock88RowsPart0Item0, case7SourceBlock88RowsPart0Item1, case7SourceBlock88RowsPart0Item2, case7SourceBlock88RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart0 :
    case7RowsForBlock88Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart0Item0 (case7BoolAndTrue case7SourceBlock88KeysPart0Item1 (case7BoolAndTrue case7SourceBlock88KeysPart0Item2 (case7BoolAndTrue case7SourceBlock88KeysPart0Item3 rfl))))

theorem case7SourceBlock88RowsPart1Item0 : case7RowOk ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock88KeysPart1Item0 : decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock88RowsPart1Item1 : case7RowOk ((88,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock88KeysPart1Item1 : decide (((88,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock88RowsPart1Item2 : case7RowOk ((88,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock88KeysPart1Item2 : decide (((88,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock88RowsPart1Item3 : case7RowOk ((88,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock88KeysPart1Item3 : decide (((88,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock88RowsPart1 : case7RowsForBlock88Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part1, List.all_cons, List.all_nil, case7SourceBlock88RowsPart1Item0, case7SourceBlock88RowsPart1Item1, case7SourceBlock88RowsPart1Item2, case7SourceBlock88RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart1 :
    case7RowsForBlock88Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart1Item0 (case7BoolAndTrue case7SourceBlock88KeysPart1Item1 (case7BoolAndTrue case7SourceBlock88KeysPart1Item2 (case7BoolAndTrue case7SourceBlock88KeysPart1Item3 rfl))))

private theorem case7SourceBlock88RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry242.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry248.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry233.2))) && (((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry235.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry243.2)))) = true := by decide +kernel

theorem case7SourceBlock88RowsPart2Item0 : case7RowOk ((88,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock88KeysPart2Item0 : decide (((88,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock88RowsPart2Item1 : case7RowOk ((88,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock88KeysPart2Item1 : decide (((88,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248 (by decide))

theorem case7SourceBlock88RowsPart2Item2 : case7RowOk ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock88KeysPart2Item2 : decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock88RowsPart2Item3 : case7RowOk ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock88KeysPart2Item3 : decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock88RowsPart2 : case7RowsForBlock88Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part2, List.all_cons, List.all_nil, case7SourceBlock88RowsPart2Item0, case7SourceBlock88RowsPart2Item1, case7SourceBlock88RowsPart2Item2, case7SourceBlock88RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart2 :
    case7RowsForBlock88Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart2Item0 (case7BoolAndTrue case7SourceBlock88KeysPart2Item1 (case7BoolAndTrue case7SourceBlock88KeysPart2Item2 (case7BoolAndTrue case7SourceBlock88KeysPart2Item3 rfl))))

theorem case7SourceBlock88RowsPart3Item0 : case7RowOk ((88,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock88KeysPart3Item0 : decide (((88,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock88RowsPart3Item1 : case7RowOk ((88,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock88KeysPart3Item1 : decide (((88,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock88RowsPart3Item2 : case7RowOk ((88,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock88KeysPart3Item2 : decide (((88,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock88RowsPart3Item3 : case7RowOk ((88,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock88KeysPart3Item3 : decide (((88,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock88RowsPart3 : case7RowsForBlock88Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part3, List.all_cons, List.all_nil, case7SourceBlock88RowsPart3Item0, case7SourceBlock88RowsPart3Item1, case7SourceBlock88RowsPart3Item2, case7SourceBlock88RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart3 :
    case7RowsForBlock88Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart3Item0 (case7BoolAndTrue case7SourceBlock88KeysPart3Item1 (case7BoolAndTrue case7SourceBlock88KeysPart3Item2 (case7BoolAndTrue case7SourceBlock88KeysPart3Item3 rfl))))

private theorem case7SourceBlock88RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry249.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry237.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry238.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry239.2))) && (((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry244.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry250.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry245.2)))) = true := by decide +kernel

theorem case7SourceBlock88RowsPart4Item0 : case7RowOk ((88,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock88KeysPart4Item0 : decide (((88,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249 (by decide))

theorem case7SourceBlock88RowsPart4Item1 : case7RowOk ((88,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock88KeysPart4Item1 : decide (((88,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock88RowsPart4Item2 : case7RowOk ((88,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock88KeysPart4Item2 : decide (((88,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock88RowsPart4Item3 : case7RowOk ((88,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock88KeysPart4Item3 : decide (((88,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock88RowsPart4 : case7RowsForBlock88Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part4, List.all_cons, List.all_nil, case7SourceBlock88RowsPart4Item0, case7SourceBlock88RowsPart4Item1, case7SourceBlock88RowsPart4Item2, case7SourceBlock88RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart4 :
    case7RowsForBlock88Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart4Item0 (case7BoolAndTrue case7SourceBlock88KeysPart4Item1 (case7BoolAndTrue case7SourceBlock88KeysPart4Item2 (case7BoolAndTrue case7SourceBlock88KeysPart4Item3 rfl))))

theorem case7SourceBlock88RowsPart5Item0 : case7RowOk ((88,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock88KeysPart5Item0 : decide (((88,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock88RowsPart5Item1 : case7RowOk ((88,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock88KeysPart5Item1 : decide (((88,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250 (by decide))

theorem case7SourceBlock88RowsPart5Item2 : case7RowOk ((88,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock88KeysPart5Item2 : decide (((88,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock88RowsPart5Item3 : case7RowOk ((88,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock88KeysPart5Item3 : decide (((88,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock88RowsPart5 : case7RowsForBlock88Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part5, List.all_cons, List.all_nil, case7SourceBlock88RowsPart5Item0, case7SourceBlock88RowsPart5Item1, case7SourceBlock88RowsPart5Item2, case7SourceBlock88RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart5 :
    case7RowsForBlock88Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart5Item0 (case7BoolAndTrue case7SourceBlock88KeysPart5Item1 (case7BoolAndTrue case7SourceBlock88KeysPart5Item2 (case7BoolAndTrue case7SourceBlock88KeysPart5Item3 rfl))))

private theorem case7SourceBlock88RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry251.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry252.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry253.2))) && (((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry263.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry264.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry255.2)))) = true := by decide +kernel

theorem case7SourceBlock88RowsPart6Item0 : case7RowOk ((88,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock88KeysPart6Item0 : decide (((88,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251 (by decide))

theorem case7SourceBlock88RowsPart6Item1 : case7RowOk ((88,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock88KeysPart6Item1 : decide (((88,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252 (by decide))

theorem case7SourceBlock88RowsPart6Item2 : case7RowOk ((88,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock88KeysPart6Item2 : decide (((88,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock88RowsPart6Item3 : case7RowOk ((88,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock88KeysPart6Item3 : decide (((88,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock88RowsPart6 : case7RowsForBlock88Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part6, List.all_cons, List.all_nil, case7SourceBlock88RowsPart6Item0, case7SourceBlock88RowsPart6Item1, case7SourceBlock88RowsPart6Item2, case7SourceBlock88RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart6 :
    case7RowsForBlock88Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart6Item0 (case7BoolAndTrue case7SourceBlock88KeysPart6Item1 (case7BoolAndTrue case7SourceBlock88KeysPart6Item2 (case7BoolAndTrue case7SourceBlock88KeysPart6Item3 rfl))))

theorem case7SourceBlock88RowsPart7Item0 : case7RowOk ((88,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock88KeysPart7Item0 : decide (((88,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock88RowsPart7Item1 : case7RowOk ((88,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock88KeysPart7Item1 : decide (((88,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock88RowsPart7Item2 : case7RowOk ((88,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock88KeysPart7Item2 : decide (((88,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264 (by decide))

theorem case7SourceBlock88RowsPart7Item3 : case7RowOk ((88,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock88KeysPart7Item3 : decide (((88,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock88RowsPart7 : case7RowsForBlock88Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part7, List.all_cons, List.all_nil, case7SourceBlock88RowsPart7Item0, case7SourceBlock88RowsPart7Item1, case7SourceBlock88RowsPart7Item2, case7SourceBlock88RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart7 :
    case7RowsForBlock88Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart7Item0 (case7BoolAndTrue case7SourceBlock88KeysPart7Item1 (case7BoolAndTrue case7SourceBlock88KeysPart7Item2 (case7BoolAndTrue case7SourceBlock88KeysPart7Item3 rfl))))

private theorem case7SourceBlock88RowsPart8Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry265.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry266.2)) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry267.2) && ((sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry283.2) && (sparseRow (case7LookupBlock case7BlockCache 88) case7BEntry241.2)))) = true := by decide +kernel

theorem case7SourceBlock88RowsPart8Item0 : case7RowOk ((88,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart8Item0_batch).1).1)
theorem case7SourceBlock88KeysPart8Item0 : decide (((88,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock88RowsPart8Item1 : case7RowOk ((88,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart8Item0_batch).1).2)
theorem case7SourceBlock88KeysPart8Item1 : decide (((88,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266 (by decide))

theorem case7SourceBlock88RowsPart8Item2 : case7RowOk ((88,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart8Item0_batch).2).1)
theorem case7SourceBlock88KeysPart8Item2 : decide (((88,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267 (by decide))

theorem case7SourceBlock88RowsPart8Item3 : case7RowOk ((88,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock88KeysPart8Item3 : decide (((88,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283 (by decide))

theorem case7SourceBlock88RowsPart8 : case7RowsForBlock88Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part8, List.all_cons, List.all_nil, case7SourceBlock88RowsPart8Item0, case7SourceBlock88RowsPart8Item1, case7SourceBlock88RowsPart8Item2, case7SourceBlock88RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock88KeysPart8 :
    case7RowsForBlock88Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((88,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart8Item0 (case7BoolAndTrue case7SourceBlock88KeysPart8Item1 (case7BoolAndTrue case7SourceBlock88KeysPart8Item2 (case7BoolAndTrue case7SourceBlock88KeysPart8Item3 rfl))))

theorem case7SourceBlock88RowsPart9Item0 : case7RowOk ((88,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((88,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock88RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock88KeysPart9Item0 : decide (((88,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((88,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock88RowsPart9 : case7RowsForBlock88Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock88Part9, List.all_cons, List.all_nil, case7SourceBlock88RowsPart9Item0, Bool.true_and]

theorem case7SourceBlock88KeysPart9 :
    case7RowsForBlock88Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock88KeysPart9Item0 rfl)

theorem case7SourceBlock88Rows :
    case7RangeCheck case7ActualBlockRowsOK 88 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock88.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock88 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock88RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock88RowsPart0 p hp

theorem case7SourceBlock88Keys :
    case7RangeCheck case7ActualBlockKeysOK 88 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock88.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock88 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock88KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock88KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
