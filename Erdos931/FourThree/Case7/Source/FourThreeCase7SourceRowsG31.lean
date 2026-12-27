module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock101Enum :
    case7RangeCheck case7RowBlockCheck 101 1 = true :=
  case7BoundedRows_check 101 (by decide +kernel)

private theorem case7SourceBlock101RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry242.2)))) = true := by decide +kernel

theorem case7SourceBlock101RowsPart0Item0 : case7RowOk ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock101KeysPart0Item0 : decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock101RowsPart0Item1 : case7RowOk ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock101KeysPart0Item1 : decide (((101,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock101RowsPart0Item2 : case7RowOk ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock101KeysPart0Item2 : decide (((101,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock101RowsPart0Item3 : case7RowOk ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock101KeysPart0Item3 : decide (((101,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock101RowsPart0 : case7RowsForBlock101Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part0, List.all_cons, List.all_nil, case7SourceBlock101RowsPart0Item0, case7SourceBlock101RowsPart0Item1, case7SourceBlock101RowsPart0Item2, case7SourceBlock101RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock101KeysPart0 :
    case7RowsForBlock101Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart0Item0 (case7BoolAndTrue case7SourceBlock101KeysPart0Item1 (case7BoolAndTrue case7SourceBlock101KeysPart0Item2 (case7BoolAndTrue case7SourceBlock101KeysPart0Item3 rfl))))

theorem case7SourceBlock101RowsPart1Item0 : case7RowOk ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock101KeysPart1Item0 : decide (((101,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock101RowsPart1Item1 : case7RowOk ((101,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock101KeysPart1Item1 : decide (((101,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock101RowsPart1Item2 : case7RowOk ((101,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock101KeysPart1Item2 : decide (((101,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock101RowsPart1Item3 : case7RowOk ((101,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock101KeysPart1Item3 : decide (((101,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock101RowsPart1 : case7RowsForBlock101Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part1, List.all_cons, List.all_nil, case7SourceBlock101RowsPart1Item0, case7SourceBlock101RowsPart1Item1, case7SourceBlock101RowsPart1Item2, case7SourceBlock101RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock101KeysPart1 :
    case7RowsForBlock101Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart1Item0 (case7BoolAndTrue case7SourceBlock101KeysPart1Item1 (case7BoolAndTrue case7SourceBlock101KeysPart1Item2 (case7BoolAndTrue case7SourceBlock101KeysPart1Item3 rfl))))

private theorem case7SourceBlock101RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry233.2)) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry235.2))) && (((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry243.2)) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry238.2)))) = true := by decide +kernel

theorem case7SourceBlock101RowsPart2Item0 : case7RowOk ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock101KeysPart2Item0 : decide (((101,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock101RowsPart2Item1 : case7RowOk ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock101KeysPart2Item1 : decide (((101,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock101RowsPart2Item2 : case7RowOk ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock101KeysPart2Item2 : decide (((101,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock101RowsPart2Item3 : case7RowOk ((101,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock101KeysPart2Item3 : decide (((101,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock101RowsPart2 : case7RowsForBlock101Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part2, List.all_cons, List.all_nil, case7SourceBlock101RowsPart2Item0, case7SourceBlock101RowsPart2Item1, case7SourceBlock101RowsPart2Item2, case7SourceBlock101RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock101KeysPart2 :
    case7RowsForBlock101Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart2Item0 (case7BoolAndTrue case7SourceBlock101KeysPart2Item1 (case7BoolAndTrue case7SourceBlock101KeysPart2Item2 (case7BoolAndTrue case7SourceBlock101KeysPart2Item3 rfl))))

theorem case7SourceBlock101RowsPart3Item0 : case7RowOk ((101,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock101KeysPart3Item0 : decide (((101,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock101RowsPart3Item1 : case7RowOk ((101,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock101KeysPart3Item1 : decide (((101,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock101RowsPart3Item2 : case7RowOk ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock101KeysPart3Item2 : decide (((101,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock101RowsPart3Item3 : case7RowOk ((101,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock101KeysPart3Item3 : decide (((101,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock101RowsPart3 : case7RowsForBlock101Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part3, List.all_cons, List.all_nil, case7SourceBlock101RowsPart3Item0, case7SourceBlock101RowsPart3Item1, case7SourceBlock101RowsPart3Item2, case7SourceBlock101RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock101KeysPart3 :
    case7RowsForBlock101Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart3Item0 (case7BoolAndTrue case7SourceBlock101KeysPart3Item1 (case7BoolAndTrue case7SourceBlock101KeysPart3Item2 (case7BoolAndTrue case7SourceBlock101KeysPart3Item3 rfl))))

private theorem case7SourceBlock101RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry244.2)) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry245.2))) && (((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry253.2)) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry263.2)))) = true := by decide +kernel

theorem case7SourceBlock101RowsPart4Item0 : case7RowOk ((101,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock101KeysPart4Item0 : decide (((101,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock101RowsPart4Item1 : case7RowOk ((101,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock101KeysPart4Item1 : decide (((101,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock101RowsPart4Item2 : case7RowOk ((101,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock101KeysPart4Item2 : decide (((101,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock101RowsPart4Item3 : case7RowOk ((101,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock101KeysPart4Item3 : decide (((101,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock101RowsPart4 : case7RowsForBlock101Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part4, List.all_cons, List.all_nil, case7SourceBlock101RowsPart4Item0, case7SourceBlock101RowsPart4Item1, case7SourceBlock101RowsPart4Item2, case7SourceBlock101RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock101KeysPart4 :
    case7RowsForBlock101Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart4Item0 (case7BoolAndTrue case7SourceBlock101KeysPart4Item1 (case7BoolAndTrue case7SourceBlock101KeysPart4Item2 (case7BoolAndTrue case7SourceBlock101KeysPart4Item3 rfl))))

theorem case7SourceBlock101RowsPart5Item0 : case7RowOk ((101,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock101KeysPart5Item0 : decide (((101,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock101RowsPart5Item1 : case7RowOk ((101,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock101KeysPart5Item1 : decide (((101,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock101RowsPart5Item2 : case7RowOk ((101,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock101KeysPart5Item2 : decide (((101,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock101RowsPart5Item3 : case7RowOk ((101,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock101KeysPart5Item3 : decide (((101,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock101RowsPart5 : case7RowsForBlock101Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part5, List.all_cons, List.all_nil, case7SourceBlock101RowsPart5Item0, case7SourceBlock101RowsPart5Item1, case7SourceBlock101RowsPart5Item2, case7SourceBlock101RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock101KeysPart5 :
    case7RowsForBlock101Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart5Item0 (case7BoolAndTrue case7SourceBlock101KeysPart5Item1 (case7BoolAndTrue case7SourceBlock101KeysPart5Item2 (case7BoolAndTrue case7SourceBlock101KeysPart5Item3 rfl))))

private theorem case7SourceBlock101RowsPart6Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry264.2) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry255.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry265.2))) && (((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry266.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry267.2)) && ((sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry283.2) && (sparseRow (case7LookupBlock case7BlockCache 101) case7BEntry284.2)))) = true := by decide +kernel

theorem case7SourceBlock101RowsPart6Item0 : case7RowOk ((101,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart6Item0_batch).1).1)
theorem case7SourceBlock101KeysPart6Item0 : decide (((101,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264 (by decide))

theorem case7SourceBlock101RowsPart6Item1 : case7RowOk ((101,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock101KeysPart6Item1 : decide (((101,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock101RowsPart6Item2 : case7RowOk ((101,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock101KeysPart6Item2 : decide (((101,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock101RowsPart6Item3 : case7RowOk ((101,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock101KeysPart6Item3 : decide (((101,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266 (by decide))

theorem case7SourceBlock101RowsPart6 : case7RowsForBlock101Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part6, List.all_cons, List.all_nil, case7SourceBlock101RowsPart6Item0, case7SourceBlock101RowsPart6Item1, case7SourceBlock101RowsPart6Item2, case7SourceBlock101RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock101KeysPart6 :
    case7RowsForBlock101Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart6Item0 (case7BoolAndTrue case7SourceBlock101KeysPart6Item1 (case7BoolAndTrue case7SourceBlock101KeysPart6Item2 (case7BoolAndTrue case7SourceBlock101KeysPart6Item3 rfl))))

theorem case7SourceBlock101RowsPart7Item0 : case7RowOk ((101,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock101KeysPart7Item0 : decide (((101,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267 (by decide))

theorem case7SourceBlock101RowsPart7Item1 : case7RowOk ((101,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock101KeysPart7Item1 : decide (((101,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283 (by decide))

theorem case7SourceBlock101RowsPart7Item2 : case7RowOk ((101,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((101,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock101RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock101KeysPart7Item2 : decide (((101,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((101,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284 (by decide))

theorem case7SourceBlock101RowsPart7 : case7RowsForBlock101Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock101Part7, List.all_cons, List.all_nil, case7SourceBlock101RowsPart7Item0, case7SourceBlock101RowsPart7Item1, case7SourceBlock101RowsPart7Item2, Bool.true_and]

theorem case7SourceBlock101KeysPart7 :
    case7RowsForBlock101Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((101,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock101KeysPart7Item0 (case7BoolAndTrue case7SourceBlock101KeysPart7Item1 (case7BoolAndTrue case7SourceBlock101KeysPart7Item2 rfl)))

theorem case7SourceBlock101Rows :
    case7RangeCheck case7ActualBlockRowsOK 101 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock101.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock101 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock101RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock101RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock101RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock101RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock101RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock101RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock101RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock101RowsPart0 p hp

theorem case7SourceBlock101Keys :
    case7RangeCheck case7ActualBlockKeysOK 101 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock101.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock101 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock101KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock101KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock101KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock101KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock101KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock101KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock101KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock101KeysPart0 p hp


theorem case7SourceBlock102Enum :
    case7RangeCheck case7RowBlockCheck 102 1 = true :=
  case7BoundedRows_check 102 (by decide +kernel)

private theorem case7SourceBlock102RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry172.2)))) = true := by decide +kernel

theorem case7SourceBlock102RowsPart0Item0 : case7RowOk ((102,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock102KeysPart0Item0 : decide (((102,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock102RowsPart0Item1 : case7RowOk ((102,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock102KeysPart0Item1 : decide (((102,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock102RowsPart0Item2 : case7RowOk ((102,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock102KeysPart0Item2 : decide (((102,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock102RowsPart0Item3 : case7RowOk ((102,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock102KeysPart0Item3 : decide (((102,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock102RowsPart0 : case7RowsForBlock102Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock102Part0, List.all_cons, List.all_nil, case7SourceBlock102RowsPart0Item0, case7SourceBlock102RowsPart0Item1, case7SourceBlock102RowsPart0Item2, case7SourceBlock102RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock102KeysPart0 :
    case7RowsForBlock102Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock102KeysPart0Item0 (case7BoolAndTrue case7SourceBlock102KeysPart0Item1 (case7BoolAndTrue case7SourceBlock102KeysPart0Item2 (case7BoolAndTrue case7SourceBlock102KeysPart0Item3 rfl))))

theorem case7SourceBlock102RowsPart1Item0 : case7RowOk ((102,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock102KeysPart1Item0 : decide (((102,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock102RowsPart1Item1 : case7RowOk ((102,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock102KeysPart1Item1 : decide (((102,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock102RowsPart1Item2 : case7RowOk ((102,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock102KeysPart1Item2 : decide (((102,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock102RowsPart1Item3 : case7RowOk ((102,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock102KeysPart1Item3 : decide (((102,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock102RowsPart1 : case7RowsForBlock102Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock102Part1, List.all_cons, List.all_nil, case7SourceBlock102RowsPart1Item0, case7SourceBlock102RowsPart1Item1, case7SourceBlock102RowsPart1Item2, case7SourceBlock102RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock102KeysPart1 :
    case7RowsForBlock102Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock102KeysPart1Item0 (case7BoolAndTrue case7SourceBlock102KeysPart1Item1 (case7BoolAndTrue case7SourceBlock102KeysPart1Item2 (case7BoolAndTrue case7SourceBlock102KeysPart1Item3 rfl))))

private theorem case7SourceBlock102RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry173.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry174.2)) && ((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry181.2))) && (((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry197.2)) && ((sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 102) case7BEntry226.2)))) = true := by decide +kernel

theorem case7SourceBlock102RowsPart2Item0 : case7RowOk ((102,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock102KeysPart2Item0 : decide (((102,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock102RowsPart2Item1 : case7RowOk ((102,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock102KeysPart2Item1 : decide (((102,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock102RowsPart2Item2 : case7RowOk ((102,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock102KeysPart2Item2 : decide (((102,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock102RowsPart2Item3 : case7RowOk ((102,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock102KeysPart2Item3 : decide (((102,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock102RowsPart2 : case7RowsForBlock102Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock102Part2, List.all_cons, List.all_nil, case7SourceBlock102RowsPart2Item0, case7SourceBlock102RowsPart2Item1, case7SourceBlock102RowsPart2Item2, case7SourceBlock102RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock102KeysPart2 :
    case7RowsForBlock102Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock102KeysPart2Item0 (case7BoolAndTrue case7SourceBlock102KeysPart2Item1 (case7BoolAndTrue case7SourceBlock102KeysPart2Item2 (case7BoolAndTrue case7SourceBlock102KeysPart2Item3 rfl))))

theorem case7SourceBlock102RowsPart3Item0 : case7RowOk ((102,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock102KeysPart3Item0 : decide (((102,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock102RowsPart3Item1 : case7RowOk ((102,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock102KeysPart3Item1 : decide (((102,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock102RowsPart3Item2 : case7RowOk ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock102KeysPart3Item2 : decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock102RowsPart3Item3 : case7RowOk ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock102RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock102KeysPart3Item3 : decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock102RowsPart3 : case7RowsForBlock102Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock102Part3, List.all_cons, List.all_nil, case7SourceBlock102RowsPart3Item0, case7SourceBlock102RowsPart3Item1, case7SourceBlock102RowsPart3Item2, case7SourceBlock102RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock102KeysPart3 :
    case7RowsForBlock102Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock102KeysPart3Item0 (case7BoolAndTrue case7SourceBlock102KeysPart3Item1 (case7BoolAndTrue case7SourceBlock102KeysPart3Item2 (case7BoolAndTrue case7SourceBlock102KeysPart3Item3 rfl))))

theorem case7SourceBlock102Rows :
    case7RangeCheck case7ActualBlockRowsOK 102 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock102.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock102 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock102RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock102RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock102RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock102RowsPart0 p hp

theorem case7SourceBlock102Keys :
    case7RangeCheck case7ActualBlockKeysOK 102 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock102.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock102 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock102KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock102KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock102KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock102KeysPart0 p hp


theorem case7SourceBlock103Enum :
    case7RangeCheck case7RowBlockCheck 103 1 = true :=
  case7BoundedRows_check 103 (by decide +kernel)

private theorem case7SourceBlock103RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry172.2)) && ((sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry226.2)))) = true := by decide +kernel

theorem case7SourceBlock103RowsPart0Item0 : case7RowOk ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock103KeysPart0Item0 : decide (((103,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock103RowsPart0Item1 : case7RowOk ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock103KeysPart0Item1 : decide (((103,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock103RowsPart0Item2 : case7RowOk ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock103KeysPart0Item2 : decide (((103,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock103RowsPart0Item3 : case7RowOk ((103,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock103KeysPart0Item3 : decide (((103,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock103RowsPart0 : case7RowsForBlock103Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock103Part0, List.all_cons, List.all_nil, case7SourceBlock103RowsPart0Item0, case7SourceBlock103RowsPart0Item1, case7SourceBlock103RowsPart0Item2, case7SourceBlock103RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock103KeysPart0 :
    case7RowsForBlock103Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock103KeysPart0Item0 (case7BoolAndTrue case7SourceBlock103KeysPart0Item1 (case7BoolAndTrue case7SourceBlock103KeysPart0Item2 (case7BoolAndTrue case7SourceBlock103KeysPart0Item3 rfl))))

theorem case7SourceBlock103RowsPart1Item0 : case7RowOk ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock103KeysPart1Item0 : decide (((103,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock103RowsPart1Item1 : case7RowOk ((103,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock103KeysPart1Item1 : decide (((103,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock103RowsPart1Item2 : case7RowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock103KeysPart1Item2 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock103RowsPart1Item3 : case7RowOk ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock103RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock103KeysPart1Item3 : decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock103RowsPart1 : case7RowsForBlock103Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock103Part1, List.all_cons, List.all_nil, case7SourceBlock103RowsPart1Item0, case7SourceBlock103RowsPart1Item1, case7SourceBlock103RowsPart1Item2, case7SourceBlock103RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock103KeysPart1 :
    case7RowsForBlock103Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock103KeysPart1Item0 (case7BoolAndTrue case7SourceBlock103KeysPart1Item1 (case7BoolAndTrue case7SourceBlock103KeysPart1Item2 (case7BoolAndTrue case7SourceBlock103KeysPart1Item3 rfl))))

private theorem case7SourceBlock103RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 103) case7BEntry232.2)) = true := by decide +kernel

theorem case7SourceBlock103RowsPart2Item0 : case7RowOk ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock103RowsPart2Item0_batch).1)
theorem case7SourceBlock103KeysPart2Item0 : decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock103RowsPart2Item1 : case7RowOk ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock103RowsPart2Item0_batch).2)
theorem case7SourceBlock103KeysPart2Item1 : decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock103RowsPart2 : case7RowsForBlock103Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock103Part2, List.all_cons, List.all_nil, case7SourceBlock103RowsPart2Item0, case7SourceBlock103RowsPart2Item1, Bool.true_and]

theorem case7SourceBlock103KeysPart2 :
    case7RowsForBlock103Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock103KeysPart2Item0 (case7BoolAndTrue case7SourceBlock103KeysPart2Item1 rfl))

theorem case7SourceBlock103Rows :
    case7RangeCheck case7ActualBlockRowsOK 103 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock103.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock103 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock103RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock103RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock103RowsPart0 p hp

theorem case7SourceBlock103Keys :
    case7RangeCheck case7ActualBlockKeysOK 103 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock103.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock103 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock103KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock103KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock103KeysPart0 p hp


theorem case7SourceBlock104Enum :
    case7RangeCheck case7RowBlockCheck 104 1 = true :=
  case7BoundedRows_check 104 (by decide +kernel)

private theorem case7SourceBlock104RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry226.2))) && (((sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry228.2)) && ((sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 104) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock104RowsPart0Item0 : case7RowOk ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock104KeysPart0Item0 : decide (((104,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock104RowsPart0Item1 : case7RowOk ((104,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock104KeysPart0Item1 : decide (((104,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock104RowsPart0Item2 : case7RowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock104KeysPart0Item2 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock104RowsPart0Item3 : case7RowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock104KeysPart0Item3 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock104RowsPart0 : case7RowsForBlock104Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock104Part0, List.all_cons, List.all_nil, case7SourceBlock104RowsPart0Item0, case7SourceBlock104RowsPart0Item1, case7SourceBlock104RowsPart0Item2, case7SourceBlock104RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock104KeysPart0 :
    case7RowsForBlock104Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((104,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock104KeysPart0Item0 (case7BoolAndTrue case7SourceBlock104KeysPart0Item1 (case7BoolAndTrue case7SourceBlock104KeysPart0Item2 (case7BoolAndTrue case7SourceBlock104KeysPart0Item3 rfl))))

theorem case7SourceBlock104RowsPart1Item0 : case7RowOk ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock104KeysPart1Item0 : decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock104RowsPart1Item1 : case7RowOk ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock104KeysPart1Item1 : decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock104RowsPart1Item2 : case7RowOk ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock104KeysPart1Item2 : decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock104RowsPart1Item3 : case7RowOk ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock104RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock104KeysPart1Item3 : decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock104RowsPart1 : case7RowsForBlock104Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock104Part1, List.all_cons, List.all_nil, case7SourceBlock104RowsPart1Item0, case7SourceBlock104RowsPart1Item1, case7SourceBlock104RowsPart1Item2, case7SourceBlock104RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock104KeysPart1 :
    case7RowsForBlock104Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock104KeysPart1Item0 (case7BoolAndTrue case7SourceBlock104KeysPart1Item1 (case7BoolAndTrue case7SourceBlock104KeysPart1Item2 (case7BoolAndTrue case7SourceBlock104KeysPart1Item3 rfl))))

theorem case7SourceBlock104Rows :
    case7RangeCheck case7ActualBlockRowsOK 104 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock104.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock104 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock104RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock104RowsPart0 p hp

theorem case7SourceBlock104Keys :
    case7RangeCheck case7ActualBlockKeysOK 104 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock104.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock104 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock104KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock104KeysPart0 p hp


theorem case7SourceBlock105Enum :
    case7RangeCheck case7RowBlockCheck 105 1 = true :=
  case7BoundedRows_check 105 (by decide +kernel)

private theorem case7SourceBlock105RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry234.2)))) = true := by decide +kernel

theorem case7SourceBlock105RowsPart0Item0 : case7RowOk ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock105KeysPart0Item0 : decide (((105,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock105RowsPart0Item1 : case7RowOk ((105,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock105KeysPart0Item1 : decide (((105,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock105RowsPart0Item2 : case7RowOk ((105,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock105KeysPart0Item2 : decide (((105,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock105RowsPart0Item3 : case7RowOk ((105,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock105KeysPart0Item3 : decide (((105,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock105RowsPart0 : case7RowsForBlock105Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock105Part0, List.all_cons, List.all_nil, case7SourceBlock105RowsPart0Item0, case7SourceBlock105RowsPart0Item1, case7SourceBlock105RowsPart0Item2, case7SourceBlock105RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock105KeysPart0 :
    case7RowsForBlock105Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock105KeysPart0Item0 (case7BoolAndTrue case7SourceBlock105KeysPart0Item1 (case7BoolAndTrue case7SourceBlock105KeysPart0Item2 (case7BoolAndTrue case7SourceBlock105KeysPart0Item3 rfl))))

theorem case7SourceBlock105RowsPart1Item0 : case7RowOk ((105,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock105KeysPart1Item0 : decide (((105,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock105RowsPart1Item1 : case7RowOk ((105,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock105KeysPart1Item1 : decide (((105,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock105RowsPart1Item2 : case7RowOk ((105,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock105KeysPart1Item2 : decide (((105,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock105RowsPart1Item3 : case7RowOk ((105,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock105RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock105KeysPart1Item3 : decide (((105,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock105RowsPart1 : case7RowsForBlock105Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock105Part1, List.all_cons, List.all_nil, case7SourceBlock105RowsPart1Item0, case7SourceBlock105RowsPart1Item1, case7SourceBlock105RowsPart1Item2, case7SourceBlock105RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock105KeysPart1 :
    case7RowsForBlock105Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock105KeysPart1Item0 (case7BoolAndTrue case7SourceBlock105KeysPart1Item1 (case7BoolAndTrue case7SourceBlock105KeysPart1Item2 (case7BoolAndTrue case7SourceBlock105KeysPart1Item3 rfl))))

private theorem case7SourceBlock105RowsPart2Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 105) case7BEntry237.2) = true := by decide +kernel

theorem case7SourceBlock105RowsPart2Item0 : case7RowOk ((105,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((105,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero case7SourceBlock105RowsPart2Item0_batch)
theorem case7SourceBlock105KeysPart2Item0 : decide (((105,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((105,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock105RowsPart2 : case7RowsForBlock105Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock105Part2, List.all_cons, List.all_nil, case7SourceBlock105RowsPart2Item0, Bool.true_and]

theorem case7SourceBlock105KeysPart2 :
    case7RowsForBlock105Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock105KeysPart2Item0 rfl)

theorem case7SourceBlock105Rows :
    case7RangeCheck case7ActualBlockRowsOK 105 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock105.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock105 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock105RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock105RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock105RowsPart0 p hp

theorem case7SourceBlock105Keys :
    case7RangeCheck case7ActualBlockKeysOK 105 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock105.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock105 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock105KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock105KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock105KeysPart0 p hp


theorem case7SourceBlock106Enum :
    case7RangeCheck case7RowBlockCheck 106 1 = true :=
  case7BoundedRows_check 106 (by decide +kernel)

private theorem case7SourceBlock106RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock106RowsPart0Item0 : case7RowOk ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock106KeysPart0Item0 : decide (((106,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock106RowsPart0Item1 : case7RowOk ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock106KeysPart0Item1 : decide (((106,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock106RowsPart0Item2 : case7RowOk ((106,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock106KeysPart0Item2 : decide (((106,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock106RowsPart0Item3 : case7RowOk ((106,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock106KeysPart0Item3 : decide (((106,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock106RowsPart0 : case7RowsForBlock106Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock106Part0, List.all_cons, List.all_nil, case7SourceBlock106RowsPart0Item0, case7SourceBlock106RowsPart0Item1, case7SourceBlock106RowsPart0Item2, case7SourceBlock106RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock106KeysPart0 :
    case7RowsForBlock106Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock106KeysPart0Item0 (case7BoolAndTrue case7SourceBlock106KeysPart0Item1 (case7BoolAndTrue case7SourceBlock106KeysPart0Item2 (case7BoolAndTrue case7SourceBlock106KeysPart0Item3 rfl))))

theorem case7SourceBlock106RowsPart1Item0 : case7RowOk ((106,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock106KeysPart1Item0 : decide (((106,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock106RowsPart1Item1 : case7RowOk ((106,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock106KeysPart1Item1 : decide (((106,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock106RowsPart1Item2 : case7RowOk ((106,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock106KeysPart1Item2 : decide (((106,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock106RowsPart1Item3 : case7RowOk ((106,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock106KeysPart1Item3 : decide (((106,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock106RowsPart1 : case7RowsForBlock106Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock106Part1, List.all_cons, List.all_nil, case7SourceBlock106RowsPart1Item0, case7SourceBlock106RowsPart1Item1, case7SourceBlock106RowsPart1Item2, case7SourceBlock106RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock106KeysPart1 :
    case7RowsForBlock106Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock106KeysPart1Item0 (case7BoolAndTrue case7SourceBlock106KeysPart1Item1 (case7BoolAndTrue case7SourceBlock106KeysPart1Item2 (case7BoolAndTrue case7SourceBlock106KeysPart1Item3 rfl))))

private theorem case7SourceBlock106RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry234.2) && ((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry237.2))) && ((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry238.2) && ((sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 106) case7BEntry253.2)))) = true := by decide +kernel

theorem case7SourceBlock106RowsPart2Item0 : case7RowOk ((106,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart2Item0_batch).1).1)
theorem case7SourceBlock106KeysPart2Item0 : decide (((106,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock106RowsPart2Item1 : case7RowOk ((106,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock106KeysPart2Item1 : decide (((106,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock106RowsPart2Item2 : case7RowOk ((106,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock106KeysPart2Item2 : decide (((106,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock106RowsPart2Item3 : case7RowOk ((106,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart2Item0_batch).2).1)
theorem case7SourceBlock106KeysPart2Item3 : decide (((106,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock106RowsPart2 : case7RowsForBlock106Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock106Part2, List.all_cons, List.all_nil, case7SourceBlock106RowsPart2Item0, case7SourceBlock106RowsPart2Item1, case7SourceBlock106RowsPart2Item2, case7SourceBlock106RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock106KeysPart2 :
    case7RowsForBlock106Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock106KeysPart2Item0 (case7BoolAndTrue case7SourceBlock106KeysPart2Item1 (case7BoolAndTrue case7SourceBlock106KeysPart2Item2 (case7BoolAndTrue case7SourceBlock106KeysPart2Item3 rfl))))

theorem case7SourceBlock106RowsPart3Item0 : case7RowOk ((106,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock106KeysPart3Item0 : decide (((106,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock106RowsPart3Item1 : case7RowOk ((106,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((106,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock106RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock106KeysPart3Item1 : decide (((106,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((106,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock106RowsPart3 : case7RowsForBlock106Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock106Part3, List.all_cons, List.all_nil, case7SourceBlock106RowsPart3Item0, case7SourceBlock106RowsPart3Item1, Bool.true_and]

theorem case7SourceBlock106KeysPart3 :
    case7RowsForBlock106Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((106,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock106KeysPart3Item0 (case7BoolAndTrue case7SourceBlock106KeysPart3Item1 rfl))

theorem case7SourceBlock106Rows :
    case7RangeCheck case7ActualBlockRowsOK 106 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock106.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock106 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock106RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock106RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock106RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock106RowsPart0 p hp

theorem case7SourceBlock106Keys :
    case7RangeCheck case7ActualBlockKeysOK 106 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock106.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock106 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock106KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock106KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock106KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock106KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
