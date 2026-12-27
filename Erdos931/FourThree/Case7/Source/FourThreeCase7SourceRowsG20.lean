module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock76Enum :
    case7RangeCheck case7RowBlockCheck 76 1 = true :=
  case7BoundedRows_check 76 (by decide +kernel)

private theorem case7SourceBlock76RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry171.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry228.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart0Item0 : case7RowOk ((76,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart0Item0 : decide (((76,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock76RowsPart0Item1 : case7RowOk ((76,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart0Item1 : decide (((76,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock76RowsPart0Item2 : case7RowOk ((76,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart0Item2 : decide (((76,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock76RowsPart0Item3 : case7RowOk ((76,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart0Item3 : decide (((76,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock76RowsPart0 : case7RowsForBlock76Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part0, List.all_cons, List.all_nil, case7SourceBlock76RowsPart0Item0, case7SourceBlock76RowsPart0Item1, case7SourceBlock76RowsPart0Item2, case7SourceBlock76RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart0 :
    case7RowsForBlock76Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart0Item0 (case7BoolAndTrue case7SourceBlock76KeysPart0Item1 (case7BoolAndTrue case7SourceBlock76KeysPart0Item2 (case7BoolAndTrue case7SourceBlock76KeysPart0Item3 rfl))))

theorem case7SourceBlock76RowsPart1Item0 : case7RowOk ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart1Item0 : decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock76RowsPart1Item1 : case7RowOk ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart1Item1 : decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock76RowsPart1Item2 : case7RowOk ((76,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart1Item2 : decide (((76,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock76RowsPart1Item3 : case7RowOk ((76,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart1Item3 : decide (((76,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock76RowsPart1 : case7RowsForBlock76Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part1, List.all_cons, List.all_nil, case7SourceBlock76RowsPart1Item0, case7SourceBlock76RowsPart1Item1, case7SourceBlock76RowsPart1Item2, case7SourceBlock76RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart1 :
    case7RowsForBlock76Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart1Item0 (case7BoolAndTrue case7SourceBlock76KeysPart1Item1 (case7BoolAndTrue case7SourceBlock76KeysPart1Item2 (case7BoolAndTrue case7SourceBlock76KeysPart1Item3 rfl))))

private theorem case7SourceBlock76RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry242.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry248.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry258.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry270.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart2Item0 : case7RowOk ((76,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart2Item0 : decide (((76,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock76RowsPart2Item1 : case7RowOk ((76,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart2Item1 : decide (((76,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock76RowsPart2Item2 : case7RowOk ((76,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart2Item2 : decide (((76,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock76RowsPart2Item3 : case7RowOk ((76,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart2Item3 : decide (((76,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock76RowsPart2 : case7RowsForBlock76Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part2, List.all_cons, List.all_nil, case7SourceBlock76RowsPart2Item0, case7SourceBlock76RowsPart2Item1, case7SourceBlock76RowsPart2Item2, case7SourceBlock76RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart2 :
    case7RowsForBlock76Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart2Item0 (case7BoolAndTrue case7SourceBlock76KeysPart2Item1 (case7BoolAndTrue case7SourceBlock76KeysPart2Item2 (case7BoolAndTrue case7SourceBlock76KeysPart2Item3 rfl))))

theorem case7SourceBlock76RowsPart3Item0 : case7RowOk ((76,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart3Item0 : decide (((76,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248 (by decide))

theorem case7SourceBlock76RowsPart3Item1 : case7RowOk ((76,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry258 case7BEntryMem258
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart3Item1 : decide (((76,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry258 case7BEntryMem258 (by decide))

theorem case7SourceBlock76RowsPart3Item2 : case7RowOk ((76,⟨3,1,1,1,10,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry270 case7BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart3Item2 : decide (((76,⟨3,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry270 case7BEntryMem270 (by decide))

theorem case7SourceBlock76RowsPart3Item3 : case7RowOk ((76,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart3Item3 : decide (((76,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock76RowsPart3 : case7RowsForBlock76Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part3, List.all_cons, List.all_nil, case7SourceBlock76RowsPart3Item0, case7SourceBlock76RowsPart3Item1, case7SourceBlock76RowsPart3Item2, case7SourceBlock76RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart3 :
    case7RowsForBlock76Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart3Item0 (case7BoolAndTrue case7SourceBlock76KeysPart3Item1 (case7BoolAndTrue case7SourceBlock76KeysPart3Item2 (case7BoolAndTrue case7SourceBlock76KeysPart3Item3 rfl))))

private theorem case7SourceBlock76RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry234.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry236.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry243.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry249.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry259.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry271.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart4Item0 : case7RowOk ((76,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart4Item0 : decide (((76,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock76RowsPart4Item1 : case7RowOk ((76,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart4Item1 : decide (((76,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock76RowsPart4Item2 : case7RowOk ((76,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart4Item2 : decide (((76,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock76RowsPart4Item3 : case7RowOk ((76,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart4Item3 : decide (((76,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock76RowsPart4 : case7RowsForBlock76Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part4, List.all_cons, List.all_nil, case7SourceBlock76RowsPart4Item0, case7SourceBlock76RowsPart4Item1, case7SourceBlock76RowsPart4Item2, case7SourceBlock76RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart4 :
    case7RowsForBlock76Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart4Item0 (case7BoolAndTrue case7SourceBlock76KeysPart4Item1 (case7BoolAndTrue case7SourceBlock76KeysPart4Item2 (case7BoolAndTrue case7SourceBlock76KeysPart4Item3 rfl))))

theorem case7SourceBlock76RowsPart5Item0 : case7RowOk ((76,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart5Item0 : decide (((76,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock76RowsPart5Item1 : case7RowOk ((76,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart5Item1 : decide (((76,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249 (by decide))

theorem case7SourceBlock76RowsPart5Item2 : case7RowOk ((76,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry259 case7BEntryMem259
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart5Item2 : decide (((76,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry259 case7BEntryMem259 (by decide))

theorem case7SourceBlock76RowsPart5Item3 : case7RowOk ((76,⟨3,1,1,1,8,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry271 case7BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart5Item3 : decide (((76,⟨3,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry271 case7BEntryMem271 (by decide))

theorem case7SourceBlock76RowsPart5 : case7RowsForBlock76Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part5, List.all_cons, List.all_nil, case7SourceBlock76RowsPart5Item0, case7SourceBlock76RowsPart5Item1, case7SourceBlock76RowsPart5Item2, case7SourceBlock76RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart5 :
    case7RowsForBlock76Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart5Item0 (case7BoolAndTrue case7SourceBlock76KeysPart5Item1 (case7BoolAndTrue case7SourceBlock76KeysPart5Item2 (case7BoolAndTrue case7SourceBlock76KeysPart5Item3 rfl))))

private theorem case7SourceBlock76RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry238.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry244.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry250.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry260.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry272.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry240.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart6Item0 : case7RowOk ((76,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart6Item0 : decide (((76,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock76RowsPart6Item1 : case7RowOk ((76,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart6Item1 : decide (((76,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock76RowsPart6Item2 : case7RowOk ((76,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart6Item2 : decide (((76,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock76RowsPart6Item3 : case7RowOk ((76,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart6Item3 : decide (((76,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock76RowsPart6 : case7RowsForBlock76Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part6, List.all_cons, List.all_nil, case7SourceBlock76RowsPart6Item0, case7SourceBlock76RowsPart6Item1, case7SourceBlock76RowsPart6Item2, case7SourceBlock76RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart6 :
    case7RowsForBlock76Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart6Item0 (case7BoolAndTrue case7SourceBlock76KeysPart6Item1 (case7BoolAndTrue case7SourceBlock76KeysPart6Item2 (case7BoolAndTrue case7SourceBlock76KeysPart6Item3 rfl))))

theorem case7SourceBlock76RowsPart7Item0 : case7RowOk ((76,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart7Item0 : decide (((76,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250 (by decide))

theorem case7SourceBlock76RowsPart7Item1 : case7RowOk ((76,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry260 case7BEntryMem260
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart7Item1 : decide (((76,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry260 case7BEntryMem260 (by decide))

theorem case7SourceBlock76RowsPart7Item2 : case7RowOk ((76,⟨3,1,1,1,6,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry272 case7BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart7Item2 : decide (((76,⟨3,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry272 case7BEntryMem272 (by decide))

theorem case7SourceBlock76RowsPart7Item3 : case7RowOk ((76,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart7Item3 : decide (((76,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock76RowsPart7 : case7RowsForBlock76Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part7, List.all_cons, List.all_nil, case7SourceBlock76RowsPart7Item0, case7SourceBlock76RowsPart7Item1, case7SourceBlock76RowsPart7Item2, case7SourceBlock76RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart7 :
    case7RowsForBlock76Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart7Item0 (case7BoolAndTrue case7SourceBlock76KeysPart7Item1 (case7BoolAndTrue case7SourceBlock76KeysPart7Item2 (case7BoolAndTrue case7SourceBlock76KeysPart7Item3 rfl))))

private theorem case7SourceBlock76RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry245.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry251.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry261.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry273.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry252.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry262.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry274.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry275.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart8Item0 : case7RowOk ((76,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart8Item0 : decide (((76,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock76RowsPart8Item1 : case7RowOk ((76,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart8Item1 : decide (((76,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251 (by decide))

theorem case7SourceBlock76RowsPart8Item2 : case7RowOk ((76,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry261 case7BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart8Item2 : decide (((76,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry261 case7BEntryMem261 (by decide))

theorem case7SourceBlock76RowsPart8Item3 : case7RowOk ((76,⟨3,1,1,1,4,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry273 case7BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart8Item3 : decide (((76,⟨3,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry273 case7BEntryMem273 (by decide))

theorem case7SourceBlock76RowsPart8 : case7RowsForBlock76Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part8, List.all_cons, List.all_nil, case7SourceBlock76RowsPart8Item0, case7SourceBlock76RowsPart8Item1, case7SourceBlock76RowsPart8Item2, case7SourceBlock76RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart8 :
    case7RowsForBlock76Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart8Item0 (case7BoolAndTrue case7SourceBlock76KeysPart8Item1 (case7BoolAndTrue case7SourceBlock76KeysPart8Item2 (case7BoolAndTrue case7SourceBlock76KeysPart8Item3 rfl))))

theorem case7SourceBlock76RowsPart9Item0 : case7RowOk ((76,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart9Item0 : decide (((76,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252 (by decide))

theorem case7SourceBlock76RowsPart9Item1 : case7RowOk ((76,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry262 case7BEntryMem262
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart9Item1 : decide (((76,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry262 case7BEntryMem262 (by decide))

theorem case7SourceBlock76RowsPart9Item2 : case7RowOk ((76,⟨3,1,1,1,2,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry274 case7BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart9Item2 : decide (((76,⟨3,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry274 case7BEntryMem274 (by decide))

theorem case7SourceBlock76RowsPart9Item3 : case7RowOk ((76,⟨3,1,1,1,0,5⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry275 case7BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart9Item3 : decide (((76,⟨3,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry275 case7BEntryMem275 (by decide))

theorem case7SourceBlock76RowsPart9 : case7RowsForBlock76Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part9, List.all_cons, List.all_nil, case7SourceBlock76RowsPart9Item0, case7SourceBlock76RowsPart9Item1, case7SourceBlock76RowsPart9Item2, case7SourceBlock76RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart9 :
    case7RowsForBlock76Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart9Item0 (case7BoolAndTrue case7SourceBlock76KeysPart9Item1 (case7BoolAndTrue case7SourceBlock76KeysPart9Item2 (case7BoolAndTrue case7SourceBlock76KeysPart9Item3 rfl))))

private theorem case7SourceBlock76RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry253.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry263.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry264.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry276.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry277.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry255.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart10Item0 : case7RowOk ((76,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart10Item0 : decide (((76,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock76RowsPart10Item1 : case7RowOk ((76,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart10Item1 : decide (((76,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock76RowsPart10Item2 : case7RowOk ((76,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart10Item2 : decide (((76,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock76RowsPart10Item3 : case7RowOk ((76,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart10Item3 : decide (((76,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock76RowsPart10 : case7RowsForBlock76Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part10, List.all_cons, List.all_nil, case7SourceBlock76RowsPart10Item0, case7SourceBlock76RowsPart10Item1, case7SourceBlock76RowsPart10Item2, case7SourceBlock76RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart10 :
    case7RowsForBlock76Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart10Item0 (case7BoolAndTrue case7SourceBlock76KeysPart10Item1 (case7BoolAndTrue case7SourceBlock76KeysPart10Item2 (case7BoolAndTrue case7SourceBlock76KeysPart10Item3 rfl))))

theorem case7SourceBlock76RowsPart11Item0 : case7RowOk ((76,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart11Item0 : decide (((76,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264 (by decide))

theorem case7SourceBlock76RowsPart11Item1 : case7RowOk ((76,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry276 case7BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart11Item1 : decide (((76,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry276 case7BEntryMem276 (by decide))

theorem case7SourceBlock76RowsPart11Item2 : case7RowOk ((76,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry277 case7BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart11Item2 : decide (((76,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry277 case7BEntryMem277 (by decide))

theorem case7SourceBlock76RowsPart11Item3 : case7RowOk ((76,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart11Item3 : decide (((76,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock76RowsPart11 : case7RowsForBlock76Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part11, List.all_cons, List.all_nil, case7SourceBlock76RowsPart11Item0, case7SourceBlock76RowsPart11Item1, case7SourceBlock76RowsPart11Item2, case7SourceBlock76RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart11 :
    case7RowsForBlock76Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart11Item0 (case7BoolAndTrue case7SourceBlock76KeysPart11Item1 (case7BoolAndTrue case7SourceBlock76KeysPart11Item2 (case7BoolAndTrue case7SourceBlock76KeysPart11Item3 rfl))))

private theorem case7SourceBlock76RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry265.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry266.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry278.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry279.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry267.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry280.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry281.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry282.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart12Item0 : case7RowOk ((76,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart12Item0 : decide (((76,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock76RowsPart12Item1 : case7RowOk ((76,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart12Item1 : decide (((76,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266 (by decide))

theorem case7SourceBlock76RowsPart12Item2 : case7RowOk ((76,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry278 case7BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart12Item2 : decide (((76,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry278 case7BEntryMem278 (by decide))

theorem case7SourceBlock76RowsPart12Item3 : case7RowOk ((76,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry279 case7BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart12Item3 : decide (((76,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry279 case7BEntryMem279 (by decide))

theorem case7SourceBlock76RowsPart12 : case7RowsForBlock76Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part12, List.all_cons, List.all_nil, case7SourceBlock76RowsPart12Item0, case7SourceBlock76RowsPart12Item1, case7SourceBlock76RowsPart12Item2, case7SourceBlock76RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart12 :
    case7RowsForBlock76Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart12Item0 (case7BoolAndTrue case7SourceBlock76KeysPart12Item1 (case7BoolAndTrue case7SourceBlock76KeysPart12Item2 (case7BoolAndTrue case7SourceBlock76KeysPart12Item3 rfl))))

theorem case7SourceBlock76RowsPart13Item0 : case7RowOk ((76,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart13Item0 : decide (((76,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267 (by decide))

theorem case7SourceBlock76RowsPart13Item1 : case7RowOk ((76,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry280 case7BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart13Item1 : decide (((76,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry280 case7BEntryMem280 (by decide))

theorem case7SourceBlock76RowsPart13Item2 : case7RowOk ((76,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry281 case7BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart13Item2 : decide (((76,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry281 case7BEntryMem281 (by decide))

theorem case7SourceBlock76RowsPart13Item3 : case7RowOk ((76,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry282 case7BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart13Item3 : decide (((76,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry282 case7BEntryMem282 (by decide))

theorem case7SourceBlock76RowsPart13 : case7RowsForBlock76Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part13, List.all_cons, List.all_nil, case7SourceBlock76RowsPart13Item0, case7SourceBlock76RowsPart13Item1, case7SourceBlock76RowsPart13Item2, case7SourceBlock76RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart13 :
    case7RowsForBlock76Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart13Item0 (case7BoolAndTrue case7SourceBlock76KeysPart13Item1 (case7BoolAndTrue case7SourceBlock76KeysPart13Item2 (case7BoolAndTrue case7SourceBlock76KeysPart13Item3 rfl))))

private theorem case7SourceBlock76RowsPart14Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry283.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry284.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry285.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry286.2))) && (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry241.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry247.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry256.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry268.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart14Item0 : case7RowOk ((76,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).1).1).1)
theorem case7SourceBlock76KeysPart14Item0 : decide (((76,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283 (by decide))

theorem case7SourceBlock76RowsPart14Item1 : case7RowOk ((76,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).1).1).2)
theorem case7SourceBlock76KeysPart14Item1 : decide (((76,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284 (by decide))

theorem case7SourceBlock76RowsPart14Item2 : case7RowOk ((76,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry285 case7BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).1).2).1)
theorem case7SourceBlock76KeysPart14Item2 : decide (((76,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry285 case7BEntryMem285 (by decide))

theorem case7SourceBlock76RowsPart14Item3 : case7RowOk ((76,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry286 case7BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).1).2).2)
theorem case7SourceBlock76KeysPart14Item3 : decide (((76,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry286 case7BEntryMem286 (by decide))

theorem case7SourceBlock76RowsPart14 : case7RowsForBlock76Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part14, List.all_cons, List.all_nil, case7SourceBlock76RowsPart14Item0, case7SourceBlock76RowsPart14Item1, case7SourceBlock76RowsPart14Item2, case7SourceBlock76RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart14 :
    case7RowsForBlock76Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart14Item0 (case7BoolAndTrue case7SourceBlock76KeysPart14Item1 (case7BoolAndTrue case7SourceBlock76KeysPart14Item2 (case7BoolAndTrue case7SourceBlock76KeysPart14Item3 rfl))))

theorem case7SourceBlock76RowsPart15Item0 : case7RowOk ((76,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).2).1).1)
theorem case7SourceBlock76KeysPart15Item0 : decide (((76,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock76RowsPart15Item1 : case7RowOk ((76,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).2).1).2)
theorem case7SourceBlock76KeysPart15Item1 : decide (((76,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247 (by decide))

theorem case7SourceBlock76RowsPart15Item2 : case7RowOk ((76,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry256 case7BEntryMem256
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart15Item2 : decide (((76,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry256 case7BEntryMem256 (by decide))

theorem case7SourceBlock76RowsPart15Item3 : case7RowOk ((76,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry268 case7BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart14Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart15Item3 : decide (((76,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry268 case7BEntryMem268 (by decide))

theorem case7SourceBlock76RowsPart15 : case7RowsForBlock76Part15.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part15, List.all_cons, List.all_nil, case7SourceBlock76RowsPart15Item0, case7SourceBlock76RowsPart15Item1, case7SourceBlock76RowsPart15Item2, case7SourceBlock76RowsPart15Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart15 :
    case7RowsForBlock76Part15.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart15Item0 (case7BoolAndTrue case7SourceBlock76KeysPart15Item1 (case7BoolAndTrue case7SourceBlock76KeysPart15Item2 (case7BoolAndTrue case7SourceBlock76KeysPart15Item3 rfl))))

private theorem case7SourceBlock76RowsPart16Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry287.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry257.2)) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry269.2) && ((sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry288.2) && (sparseRow (case7LookupBlock case7BlockCache 76) case7BEntry289.2)))) = true := by decide +kernel

theorem case7SourceBlock76RowsPart16Item0 : case7RowOk ((76,⟨3,1,2,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry287 case7BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart16Item0_batch).1).1)
theorem case7SourceBlock76KeysPart16Item0 : decide (((76,⟨3,1,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry287 case7BEntryMem287 (by decide))

theorem case7SourceBlock76RowsPart16Item1 : case7RowOk ((76,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry257 case7BEntryMem257
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart16Item0_batch).1).2)
theorem case7SourceBlock76KeysPart16Item1 : decide (((76,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry257 case7BEntryMem257 (by decide))

theorem case7SourceBlock76RowsPart16Item2 : case7RowOk ((76,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry269 case7BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart16Item0_batch).2).1)
theorem case7SourceBlock76KeysPart16Item2 : decide (((76,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry269 case7BEntryMem269 (by decide))

theorem case7SourceBlock76RowsPart16Item3 : case7RowOk ((76,⟨3,1,2,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry288 case7BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart16Item0_batch).2).2).1)
theorem case7SourceBlock76KeysPart16Item3 : decide (((76,⟨3,1,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry288 case7BEntryMem288 (by decide))

theorem case7SourceBlock76RowsPart16 : case7RowsForBlock76Part16.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part16, List.all_cons, List.all_nil, case7SourceBlock76RowsPart16Item0, case7SourceBlock76RowsPart16Item1, case7SourceBlock76RowsPart16Item2, case7SourceBlock76RowsPart16Item3, Bool.true_and]

theorem case7SourceBlock76KeysPart16 :
    case7RowsForBlock76Part16.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((76,⟨3,1,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart16Item0 (case7BoolAndTrue case7SourceBlock76KeysPart16Item1 (case7BoolAndTrue case7SourceBlock76KeysPart16Item2 (case7BoolAndTrue case7SourceBlock76KeysPart16Item3 rfl))))

theorem case7SourceBlock76RowsPart17Item0 : case7RowOk ((76,⟨3,1,2,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((76,⟨3,1,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry289 case7BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock76RowsPart16Item0_batch).2).2).2)
theorem case7SourceBlock76KeysPart17Item0 : decide (((76,⟨3,1,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((76,⟨3,1,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry289 case7BEntryMem289 (by decide))

theorem case7SourceBlock76RowsPart17 : case7RowsForBlock76Part17.all case7RowOk = true := by
  simp only [case7RowsForBlock76Part17, List.all_cons, List.all_nil, case7SourceBlock76RowsPart17Item0, Bool.true_and]

theorem case7SourceBlock76KeysPart17 :
    case7RowsForBlock76Part17.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨3,1,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock76KeysPart17Item0 rfl)

theorem case7SourceBlock76Rows :
    case7RangeCheck case7ActualBlockRowsOK 76 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock76.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock76 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock76RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock76RowsPart0 p hp

theorem case7SourceBlock76Keys :
    case7RangeCheck case7ActualBlockKeysOK 76 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock76.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock76 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock76KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock76KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
