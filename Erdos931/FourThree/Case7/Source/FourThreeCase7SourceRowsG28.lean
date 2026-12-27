module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock89Enum :
    case7RangeCheck case7RowBlockCheck 89 1 = true :=
  case7BoundedRows_check 89 (by decide +kernel)

private theorem case7SourceBlock89RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry242.2)))) = true := by decide +kernel

theorem case7SourceBlock89RowsPart0Item0 : case7RowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock89KeysPart0Item0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock89RowsPart0Item1 : case7RowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock89KeysPart0Item1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock89RowsPart0Item2 : case7RowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock89KeysPart0Item2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock89RowsPart0Item3 : case7RowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock89KeysPart0Item3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock89RowsPart0 : case7RowsForBlock89Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part0, List.all_cons, List.all_nil, case7SourceBlock89RowsPart0Item0, case7SourceBlock89RowsPart0Item1, case7SourceBlock89RowsPart0Item2, case7SourceBlock89RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart0 :
    case7RowsForBlock89Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart0Item0 (case7BoolAndTrue case7SourceBlock89KeysPart0Item1 (case7BoolAndTrue case7SourceBlock89KeysPart0Item2 (case7BoolAndTrue case7SourceBlock89KeysPart0Item3 rfl))))

theorem case7SourceBlock89RowsPart1Item0 : case7RowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock89KeysPart1Item0 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock89RowsPart1Item1 : case7RowOk ((89,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock89KeysPart1Item1 : decide (((89,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock89RowsPart1Item2 : case7RowOk ((89,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock89KeysPart1Item2 : decide (((89,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock89RowsPart1Item3 : case7RowOk ((89,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock89KeysPart1Item3 : decide (((89,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock89RowsPart1 : case7RowsForBlock89Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part1, List.all_cons, List.all_nil, case7SourceBlock89RowsPart1Item0, case7SourceBlock89RowsPart1Item1, case7SourceBlock89RowsPart1Item2, case7SourceBlock89RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart1 :
    case7RowsForBlock89Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart1Item0 (case7BoolAndTrue case7SourceBlock89KeysPart1Item1 (case7BoolAndTrue case7SourceBlock89KeysPart1Item2 (case7BoolAndTrue case7SourceBlock89KeysPart1Item3 rfl))))

private theorem case7SourceBlock89RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry248.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry258.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry233.2))) && (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry235.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry243.2)))) = true := by decide +kernel

theorem case7SourceBlock89RowsPart2Item0 : case7RowOk ((89,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock89KeysPart2Item0 : decide (((89,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248 (by decide))

theorem case7SourceBlock89RowsPart2Item1 : case7RowOk ((89,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry258 case7BEntryMem258
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock89KeysPart2Item1 : decide (((89,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry258 case7BEntryMem258 (by decide))

theorem case7SourceBlock89RowsPart2Item2 : case7RowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock89KeysPart2Item2 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock89RowsPart2Item3 : case7RowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock89KeysPart2Item3 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock89RowsPart2 : case7RowsForBlock89Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part2, List.all_cons, List.all_nil, case7SourceBlock89RowsPart2Item0, case7SourceBlock89RowsPart2Item1, case7SourceBlock89RowsPart2Item2, case7SourceBlock89RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart2 :
    case7RowsForBlock89Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart2Item0 (case7BoolAndTrue case7SourceBlock89KeysPart2Item1 (case7BoolAndTrue case7SourceBlock89KeysPart2Item2 (case7BoolAndTrue case7SourceBlock89KeysPart2Item3 rfl))))

theorem case7SourceBlock89RowsPart3Item0 : case7RowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock89KeysPart3Item0 : decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock89RowsPart3Item1 : case7RowOk ((89,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock89KeysPart3Item1 : decide (((89,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock89RowsPart3Item2 : case7RowOk ((89,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock89KeysPart3Item2 : decide (((89,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock89RowsPart3Item3 : case7RowOk ((89,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock89KeysPart3Item3 : decide (((89,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock89RowsPart3 : case7RowsForBlock89Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part3, List.all_cons, List.all_nil, case7SourceBlock89RowsPart3Item0, case7SourceBlock89RowsPart3Item1, case7SourceBlock89RowsPart3Item2, case7SourceBlock89RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart3 :
    case7RowsForBlock89Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart3Item0 (case7BoolAndTrue case7SourceBlock89KeysPart3Item1 (case7BoolAndTrue case7SourceBlock89KeysPart3Item2 (case7BoolAndTrue case7SourceBlock89KeysPart3Item3 rfl))))

private theorem case7SourceBlock89RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry249.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry259.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry238.2))) && (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry244.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry250.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry260.2)))) = true := by decide +kernel

theorem case7SourceBlock89RowsPart4Item0 : case7RowOk ((89,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock89KeysPart4Item0 : decide (((89,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249 (by decide))

theorem case7SourceBlock89RowsPart4Item1 : case7RowOk ((89,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry259 case7BEntryMem259
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock89KeysPart4Item1 : decide (((89,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry259 case7BEntryMem259 (by decide))

theorem case7SourceBlock89RowsPart4Item2 : case7RowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock89KeysPart4Item2 : decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock89RowsPart4Item3 : case7RowOk ((89,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock89KeysPart4Item3 : decide (((89,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock89RowsPart4 : case7RowsForBlock89Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part4, List.all_cons, List.all_nil, case7SourceBlock89RowsPart4Item0, case7SourceBlock89RowsPart4Item1, case7SourceBlock89RowsPart4Item2, case7SourceBlock89RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart4 :
    case7RowsForBlock89Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart4Item0 (case7BoolAndTrue case7SourceBlock89KeysPart4Item1 (case7BoolAndTrue case7SourceBlock89KeysPart4Item2 (case7BoolAndTrue case7SourceBlock89KeysPart4Item3 rfl))))

theorem case7SourceBlock89RowsPart5Item0 : case7RowOk ((89,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock89KeysPart5Item0 : decide (((89,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock89RowsPart5Item1 : case7RowOk ((89,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock89KeysPart5Item1 : decide (((89,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock89RowsPart5Item2 : case7RowOk ((89,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock89KeysPart5Item2 : decide (((89,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250 (by decide))

theorem case7SourceBlock89RowsPart5Item3 : case7RowOk ((89,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry260 case7BEntryMem260
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock89KeysPart5Item3 : decide (((89,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry260 case7BEntryMem260 (by decide))

theorem case7SourceBlock89RowsPart5 : case7RowsForBlock89Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part5, List.all_cons, List.all_nil, case7SourceBlock89RowsPart5Item0, case7SourceBlock89RowsPart5Item1, case7SourceBlock89RowsPart5Item2, case7SourceBlock89RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart5 :
    case7RowsForBlock89Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart5Item0 (case7BoolAndTrue case7SourceBlock89KeysPart5Item1 (case7BoolAndTrue case7SourceBlock89KeysPart5Item2 (case7BoolAndTrue case7SourceBlock89KeysPart5Item3 rfl))))

private theorem case7SourceBlock89RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry245.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry251.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry261.2))) && (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry252.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry262.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry253.2)))) = true := by decide +kernel

theorem case7SourceBlock89RowsPart6Item0 : case7RowOk ((89,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock89KeysPart6Item0 : decide (((89,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock89RowsPart6Item1 : case7RowOk ((89,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock89KeysPart6Item1 : decide (((89,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock89RowsPart6Item2 : case7RowOk ((89,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock89KeysPart6Item2 : decide (((89,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251 (by decide))

theorem case7SourceBlock89RowsPart6Item3 : case7RowOk ((89,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry261 case7BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock89KeysPart6Item3 : decide (((89,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry261 case7BEntryMem261 (by decide))

theorem case7SourceBlock89RowsPart6 : case7RowsForBlock89Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part6, List.all_cons, List.all_nil, case7SourceBlock89RowsPart6Item0, case7SourceBlock89RowsPart6Item1, case7SourceBlock89RowsPart6Item2, case7SourceBlock89RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart6 :
    case7RowsForBlock89Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart6Item0 (case7BoolAndTrue case7SourceBlock89KeysPart6Item1 (case7BoolAndTrue case7SourceBlock89KeysPart6Item2 (case7BoolAndTrue case7SourceBlock89KeysPart6Item3 rfl))))

theorem case7SourceBlock89RowsPart7Item0 : case7RowOk ((89,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock89KeysPart7Item0 : decide (((89,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252 (by decide))

theorem case7SourceBlock89RowsPart7Item1 : case7RowOk ((89,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry262 case7BEntryMem262
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock89KeysPart7Item1 : decide (((89,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry262 case7BEntryMem262 (by decide))

theorem case7SourceBlock89RowsPart7Item2 : case7RowOk ((89,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock89KeysPart7Item2 : decide (((89,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock89RowsPart7Item3 : case7RowOk ((89,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock89KeysPart7Item3 : decide (((89,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock89RowsPart7 : case7RowsForBlock89Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part7, List.all_cons, List.all_nil, case7SourceBlock89RowsPart7Item0, case7SourceBlock89RowsPart7Item1, case7SourceBlock89RowsPart7Item2, case7SourceBlock89RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart7 :
    case7RowsForBlock89Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart7Item0 (case7BoolAndTrue case7SourceBlock89KeysPart7Item1 (case7BoolAndTrue case7SourceBlock89KeysPart7Item2 (case7BoolAndTrue case7SourceBlock89KeysPart7Item3 rfl))))

private theorem case7SourceBlock89RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry263.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry264.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry276.2))) && (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry277.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry255.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry265.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry266.2)))) = true := by decide +kernel

theorem case7SourceBlock89RowsPart8Item0 : case7RowOk ((89,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock89KeysPart8Item0 : decide (((89,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock89RowsPart8Item1 : case7RowOk ((89,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock89KeysPart8Item1 : decide (((89,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock89RowsPart8Item2 : case7RowOk ((89,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock89KeysPart8Item2 : decide (((89,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264 (by decide))

theorem case7SourceBlock89RowsPart8Item3 : case7RowOk ((89,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry276 case7BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock89KeysPart8Item3 : decide (((89,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry276 case7BEntryMem276 (by decide))

theorem case7SourceBlock89RowsPart8 : case7RowsForBlock89Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part8, List.all_cons, List.all_nil, case7SourceBlock89RowsPart8Item0, case7SourceBlock89RowsPart8Item1, case7SourceBlock89RowsPart8Item2, case7SourceBlock89RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart8 :
    case7RowsForBlock89Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart8Item0 (case7BoolAndTrue case7SourceBlock89KeysPart8Item1 (case7BoolAndTrue case7SourceBlock89KeysPart8Item2 (case7BoolAndTrue case7SourceBlock89KeysPart8Item3 rfl))))

theorem case7SourceBlock89RowsPart9Item0 : case7RowOk ((89,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry277 case7BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock89KeysPart9Item0 : decide (((89,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry277 case7BEntryMem277 (by decide))

theorem case7SourceBlock89RowsPart9Item1 : case7RowOk ((89,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock89KeysPart9Item1 : decide (((89,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock89RowsPart9Item2 : case7RowOk ((89,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock89KeysPart9Item2 : decide (((89,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock89RowsPart9Item3 : case7RowOk ((89,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock89KeysPart9Item3 : decide (((89,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266 (by decide))

theorem case7SourceBlock89RowsPart9 : case7RowsForBlock89Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part9, List.all_cons, List.all_nil, case7SourceBlock89RowsPart9Item0, case7SourceBlock89RowsPart9Item1, case7SourceBlock89RowsPart9Item2, case7SourceBlock89RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart9 :
    case7RowsForBlock89Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart9Item0 (case7BoolAndTrue case7SourceBlock89KeysPart9Item1 (case7BoolAndTrue case7SourceBlock89KeysPart9Item2 (case7BoolAndTrue case7SourceBlock89KeysPart9Item3 rfl))))

private theorem case7SourceBlock89RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry278.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry279.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry267.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry280.2))) && (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry281.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry282.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry283.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry284.2)))) = true := by decide +kernel

theorem case7SourceBlock89RowsPart10Item0 : case7RowOk ((89,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry278 case7BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock89KeysPart10Item0 : decide (((89,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry278 case7BEntryMem278 (by decide))

theorem case7SourceBlock89RowsPart10Item1 : case7RowOk ((89,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry279 case7BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock89KeysPart10Item1 : decide (((89,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry279 case7BEntryMem279 (by decide))

theorem case7SourceBlock89RowsPart10Item2 : case7RowOk ((89,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock89KeysPart10Item2 : decide (((89,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267 (by decide))

theorem case7SourceBlock89RowsPart10Item3 : case7RowOk ((89,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry280 case7BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock89KeysPart10Item3 : decide (((89,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry280 case7BEntryMem280 (by decide))

theorem case7SourceBlock89RowsPart10 : case7RowsForBlock89Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part10, List.all_cons, List.all_nil, case7SourceBlock89RowsPart10Item0, case7SourceBlock89RowsPart10Item1, case7SourceBlock89RowsPart10Item2, case7SourceBlock89RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart10 :
    case7RowsForBlock89Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart10Item0 (case7BoolAndTrue case7SourceBlock89KeysPart10Item1 (case7BoolAndTrue case7SourceBlock89KeysPart10Item2 (case7BoolAndTrue case7SourceBlock89KeysPart10Item3 rfl))))

theorem case7SourceBlock89RowsPart11Item0 : case7RowOk ((89,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry281 case7BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock89KeysPart11Item0 : decide (((89,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry281 case7BEntryMem281 (by decide))

theorem case7SourceBlock89RowsPart11Item1 : case7RowOk ((89,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry282 case7BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock89KeysPart11Item1 : decide (((89,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry282 case7BEntryMem282 (by decide))

theorem case7SourceBlock89RowsPart11Item2 : case7RowOk ((89,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock89KeysPart11Item2 : decide (((89,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283 (by decide))

theorem case7SourceBlock89RowsPart11Item3 : case7RowOk ((89,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock89KeysPart11Item3 : decide (((89,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284 (by decide))

theorem case7SourceBlock89RowsPart11 : case7RowsForBlock89Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part11, List.all_cons, List.all_nil, case7SourceBlock89RowsPart11Item0, case7SourceBlock89RowsPart11Item1, case7SourceBlock89RowsPart11Item2, case7SourceBlock89RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart11 :
    case7RowsForBlock89Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart11Item0 (case7BoolAndTrue case7SourceBlock89KeysPart11Item1 (case7BoolAndTrue case7SourceBlock89KeysPart11Item2 (case7BoolAndTrue case7SourceBlock89KeysPart11Item3 rfl))))

private theorem case7SourceBlock89RowsPart12Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry285.2) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry305.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry286.2))) && (((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry308.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry313.2)) && ((sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry241.2) && (sparseRow (case7LookupBlock case7BlockCache 89) case7BEntry247.2)))) = true := by decide +kernel

theorem case7SourceBlock89RowsPart12Item0 : case7RowOk ((89,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry285 case7BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart12Item0_batch).1).1)
theorem case7SourceBlock89KeysPart12Item0 : decide (((89,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry285 case7BEntryMem285 (by decide))

theorem case7SourceBlock89RowsPart12Item1 : case7RowOk ((89,⟨3,1,1,3,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry305 case7BEntryMem305
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock89KeysPart12Item1 : decide (((89,⟨3,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,3,3,0⟩) : ℕ × Case7RowKey) case7BEntry305 case7BEntryMem305 (by decide))

theorem case7SourceBlock89RowsPart12Item2 : case7RowOk ((89,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry286 case7BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock89KeysPart12Item2 : decide (((89,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry286 case7BEntryMem286 (by decide))

theorem case7SourceBlock89RowsPart12Item3 : case7RowOk ((89,⟨3,1,1,3,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry308 case7BEntryMem308
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock89KeysPart12Item3 : decide (((89,⟨3,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,3,1,1⟩) : ℕ × Case7RowKey) case7BEntry308 case7BEntryMem308 (by decide))

theorem case7SourceBlock89RowsPart12 : case7RowsForBlock89Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part12, List.all_cons, List.all_nil, case7SourceBlock89RowsPart12Item0, case7SourceBlock89RowsPart12Item1, case7SourceBlock89RowsPart12Item2, case7SourceBlock89RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock89KeysPart12 :
    case7RowsForBlock89Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,3,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,1,3,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart12Item0 (case7BoolAndTrue case7SourceBlock89KeysPart12Item1 (case7BoolAndTrue case7SourceBlock89KeysPart12Item2 (case7BoolAndTrue case7SourceBlock89KeysPart12Item3 rfl))))

theorem case7SourceBlock89RowsPart13Item0 : case7RowOk ((89,⟨3,1,1,4,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry313 case7BEntryMem313
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock89KeysPart13Item0 : decide (((89,⟨3,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,1,4,0,0⟩) : ℕ × Case7RowKey) case7BEntry313 case7BEntryMem313 (by decide))

theorem case7SourceBlock89RowsPart13Item1 : case7RowOk ((89,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock89KeysPart13Item1 : decide (((89,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock89RowsPart13Item2 : case7RowOk ((89,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((89,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock89RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock89KeysPart13Item2 : decide (((89,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((89,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247 (by decide))

theorem case7SourceBlock89RowsPart13 : case7RowsForBlock89Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock89Part13, List.all_cons, List.all_nil, case7SourceBlock89RowsPart13Item0, case7SourceBlock89RowsPart13Item1, case7SourceBlock89RowsPart13Item2, Bool.true_and]

theorem case7SourceBlock89KeysPart13 :
    case7RowsForBlock89Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,4,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((89,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock89KeysPart13Item0 (case7BoolAndTrue case7SourceBlock89KeysPart13Item1 (case7BoolAndTrue case7SourceBlock89KeysPart13Item2 rfl)))

theorem case7SourceBlock89Rows :
    case7RangeCheck case7ActualBlockRowsOK 89 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock89.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock89 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock89RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock89RowsPart0 p hp

theorem case7SourceBlock89Keys :
    case7RangeCheck case7ActualBlockKeysOK 89 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock89.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock89 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock89KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock89KeysPart0 p hp


theorem case7SourceBlock90Enum :
    case7RangeCheck case7RowBlockCheck 90 1 = true :=
  case7BoundedRows_check 90 (by decide +kernel)

private theorem case7SourceBlock90RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry167.2)))) = true := by decide +kernel

theorem case7SourceBlock90RowsPart0Item0 : case7RowOk ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock90KeysPart0Item0 : decide (((90,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock90RowsPart0Item1 : case7RowOk ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock90KeysPart0Item1 : decide (((90,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock90RowsPart0Item2 : case7RowOk ((90,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock90KeysPart0Item2 : decide (((90,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock90RowsPart0Item3 : case7RowOk ((90,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock90KeysPart0Item3 : decide (((90,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock90RowsPart0 : case7RowsForBlock90Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part0, List.all_cons, List.all_nil, case7SourceBlock90RowsPart0Item0, case7SourceBlock90RowsPart0Item1, case7SourceBlock90RowsPart0Item2, case7SourceBlock90RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart0 :
    case7RowsForBlock90Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart0Item0 (case7BoolAndTrue case7SourceBlock90KeysPart0Item1 (case7BoolAndTrue case7SourceBlock90KeysPart0Item2 (case7BoolAndTrue case7SourceBlock90KeysPart0Item3 rfl))))

theorem case7SourceBlock90RowsPart1Item0 : case7RowOk ((90,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock90KeysPart1Item0 : decide (((90,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock90RowsPart1Item1 : case7RowOk ((90,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock90KeysPart1Item1 : decide (((90,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock90RowsPart1Item2 : case7RowOk ((90,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock90KeysPart1Item2 : decide (((90,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock90RowsPart1Item3 : case7RowOk ((90,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock90KeysPart1Item3 : decide (((90,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167 (by decide))

theorem case7SourceBlock90RowsPart1 : case7RowsForBlock90Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part1, List.all_cons, List.all_nil, case7SourceBlock90RowsPart1Item0, case7SourceBlock90RowsPart1Item1, case7SourceBlock90RowsPart1Item2, case7SourceBlock90RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart1 :
    case7RowsForBlock90Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart1Item0 (case7BoolAndTrue case7SourceBlock90KeysPart1Item1 (case7BoolAndTrue case7SourceBlock90KeysPart1Item2 (case7BoolAndTrue case7SourceBlock90KeysPart1Item3 rfl))))

private theorem case7SourceBlock90RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry172.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry173.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry174.2))) && (((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry175.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry176.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry181.2)))) = true := by decide +kernel

theorem case7SourceBlock90RowsPart2Item0 : case7RowOk ((90,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock90KeysPart2Item0 : decide (((90,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock90RowsPart2Item1 : case7RowOk ((90,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock90KeysPart2Item1 : decide (((90,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock90RowsPart2Item2 : case7RowOk ((90,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock90KeysPart2Item2 : decide (((90,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock90RowsPart2Item3 : case7RowOk ((90,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock90KeysPart2Item3 : decide (((90,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock90RowsPart2 : case7RowsForBlock90Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part2, List.all_cons, List.all_nil, case7SourceBlock90RowsPart2Item0, case7SourceBlock90RowsPart2Item1, case7SourceBlock90RowsPart2Item2, case7SourceBlock90RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart2 :
    case7RowsForBlock90Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart2Item0 (case7BoolAndTrue case7SourceBlock90KeysPart2Item1 (case7BoolAndTrue case7SourceBlock90KeysPart2Item2 (case7BoolAndTrue case7SourceBlock90KeysPart2Item3 rfl))))

theorem case7SourceBlock90RowsPart3Item0 : case7RowOk ((90,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock90KeysPart3Item0 : decide (((90,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock90RowsPart3Item1 : case7RowOk ((90,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock90KeysPart3Item1 : decide (((90,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176 (by decide))

theorem case7SourceBlock90RowsPart3Item2 : case7RowOk ((90,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock90KeysPart3Item2 : decide (((90,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock90RowsPart3Item3 : case7RowOk ((90,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock90KeysPart3Item3 : decide (((90,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock90RowsPart3 : case7RowsForBlock90Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part3, List.all_cons, List.all_nil, case7SourceBlock90RowsPart3Item0, case7SourceBlock90RowsPart3Item1, case7SourceBlock90RowsPart3Item2, case7SourceBlock90RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart3 :
    case7RowsForBlock90Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart3Item0 (case7BoolAndTrue case7SourceBlock90KeysPart3Item1 (case7BoolAndTrue case7SourceBlock90KeysPart3Item2 (case7BoolAndTrue case7SourceBlock90KeysPart3Item3 rfl))))

private theorem case7SourceBlock90RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry183.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry187.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry188.2))) && (((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry197.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry198.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry199.2)))) = true := by decide +kernel

theorem case7SourceBlock90RowsPart4Item0 : case7RowOk ((90,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock90KeysPart4Item0 : decide (((90,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock90RowsPart4Item1 : case7RowOk ((90,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock90KeysPart4Item1 : decide (((90,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183 (by decide))

theorem case7SourceBlock90RowsPart4Item2 : case7RowOk ((90,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock90KeysPart4Item2 : decide (((90,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock90RowsPart4Item3 : case7RowOk ((90,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock90KeysPart4Item3 : decide (((90,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188 (by decide))

theorem case7SourceBlock90RowsPart4 : case7RowsForBlock90Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part4, List.all_cons, List.all_nil, case7SourceBlock90RowsPart4Item0, case7SourceBlock90RowsPart4Item1, case7SourceBlock90RowsPart4Item2, case7SourceBlock90RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart4 :
    case7RowsForBlock90Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart4Item0 (case7BoolAndTrue case7SourceBlock90KeysPart4Item1 (case7BoolAndTrue case7SourceBlock90KeysPart4Item2 (case7BoolAndTrue case7SourceBlock90KeysPart4Item3 rfl))))

theorem case7SourceBlock90RowsPart5Item0 : case7RowOk ((90,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock90KeysPart5Item0 : decide (((90,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock90RowsPart5Item1 : case7RowOk ((90,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock90KeysPart5Item1 : decide (((90,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock90RowsPart5Item2 : case7RowOk ((90,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock90KeysPart5Item2 : decide (((90,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198 (by decide))

theorem case7SourceBlock90RowsPart5Item3 : case7RowOk ((90,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock90KeysPart5Item3 : decide (((90,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199 (by decide))

theorem case7SourceBlock90RowsPart5 : case7RowsForBlock90Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part5, List.all_cons, List.all_nil, case7SourceBlock90RowsPart5Item0, case7SourceBlock90RowsPart5Item1, case7SourceBlock90RowsPart5Item2, case7SourceBlock90RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart5 :
    case7RowsForBlock90Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart5Item0 (case7BoolAndTrue case7SourceBlock90KeysPart5Item1 (case7BoolAndTrue case7SourceBlock90KeysPart5Item2 (case7BoolAndTrue case7SourceBlock90KeysPart5Item3 rfl))))

private theorem case7SourceBlock90RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry203.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry204.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry226.2))) && (((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry228.2)) && ((sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 90) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock90RowsPart6Item0 : case7RowOk ((90,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock90KeysPart6Item0 : decide (((90,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203 (by decide))

theorem case7SourceBlock90RowsPart6Item1 : case7RowOk ((90,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock90KeysPart6Item1 : decide (((90,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204 (by decide))

theorem case7SourceBlock90RowsPart6Item2 : case7RowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock90KeysPart6Item2 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock90RowsPart6Item3 : case7RowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock90KeysPart6Item3 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock90RowsPart6 : case7RowsForBlock90Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part6, List.all_cons, List.all_nil, case7SourceBlock90RowsPart6Item0, case7SourceBlock90RowsPart6Item1, case7SourceBlock90RowsPart6Item2, case7SourceBlock90RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart6 :
    case7RowsForBlock90Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart6Item0 (case7BoolAndTrue case7SourceBlock90KeysPart6Item1 (case7BoolAndTrue case7SourceBlock90KeysPart6Item2 (case7BoolAndTrue case7SourceBlock90KeysPart6Item3 rfl))))

theorem case7SourceBlock90RowsPart7Item0 : case7RowOk ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock90KeysPart7Item0 : decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock90RowsPart7Item1 : case7RowOk ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock90KeysPart7Item1 : decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock90RowsPart7Item2 : case7RowOk ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock90KeysPart7Item2 : decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock90RowsPart7Item3 : case7RowOk ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock90RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock90KeysPart7Item3 : decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock90RowsPart7 : case7RowsForBlock90Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock90Part7, List.all_cons, List.all_nil, case7SourceBlock90RowsPart7Item0, case7SourceBlock90RowsPart7Item1, case7SourceBlock90RowsPart7Item2, case7SourceBlock90RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock90KeysPart7 :
    case7RowsForBlock90Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock90KeysPart7Item0 (case7BoolAndTrue case7SourceBlock90KeysPart7Item1 (case7BoolAndTrue case7SourceBlock90KeysPart7Item2 (case7BoolAndTrue case7SourceBlock90KeysPart7Item3 rfl))))

theorem case7SourceBlock90Rows :
    case7RangeCheck case7ActualBlockRowsOK 90 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock90.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock90 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock90RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock90RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock90RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock90RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock90RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock90RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock90RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock90RowsPart0 p hp

theorem case7SourceBlock90Keys :
    case7RangeCheck case7ActualBlockKeysOK 90 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock90.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock90 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock90KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock90KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock90KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock90KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock90KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock90KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock90KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock90KeysPart0 p hp


theorem case7SourceBlock91Enum :
    case7RangeCheck case7RowBlockCheck 91 1 = true :=
  case7BoundedRows_check 91 (by decide +kernel)

private theorem case7SourceBlock91RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry172.2)))) = true := by decide +kernel

theorem case7SourceBlock91RowsPart0Item0 : case7RowOk ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock91KeysPart0Item0 : decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock91RowsPart0Item1 : case7RowOk ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock91KeysPart0Item1 : decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock91RowsPart0Item2 : case7RowOk ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock91KeysPart0Item2 : decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock91RowsPart0Item3 : case7RowOk ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock91KeysPart0Item3 : decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock91RowsPart0 : case7RowsForBlock91Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock91Part0, List.all_cons, List.all_nil, case7SourceBlock91RowsPart0Item0, case7SourceBlock91RowsPart0Item1, case7SourceBlock91RowsPart0Item2, case7SourceBlock91RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock91KeysPart0 :
    case7RowsForBlock91Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock91KeysPart0Item0 (case7BoolAndTrue case7SourceBlock91KeysPart0Item1 (case7BoolAndTrue case7SourceBlock91KeysPart0Item2 (case7BoolAndTrue case7SourceBlock91KeysPart0Item3 rfl))))

theorem case7SourceBlock91RowsPart1Item0 : case7RowOk ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock91KeysPart1Item0 : decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock91RowsPart1Item1 : case7RowOk ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock91KeysPart1Item1 : decide (((91,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock91RowsPart1Item2 : case7RowOk ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock91KeysPart1Item2 : decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock91RowsPart1Item3 : case7RowOk ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock91KeysPart1Item3 : decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock91RowsPart1 : case7RowsForBlock91Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock91Part1, List.all_cons, List.all_nil, case7SourceBlock91RowsPart1Item0, case7SourceBlock91RowsPart1Item1, case7SourceBlock91RowsPart1Item2, case7SourceBlock91RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock91KeysPart1 :
    case7RowsForBlock91Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock91KeysPart1Item0 (case7BoolAndTrue case7SourceBlock91KeysPart1Item1 (case7BoolAndTrue case7SourceBlock91KeysPart1Item2 (case7BoolAndTrue case7SourceBlock91KeysPart1Item3 rfl))))

private theorem case7SourceBlock91RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry173.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry174.2)) && ((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry181.2))) && (((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry228.2)))) = true := by decide +kernel

theorem case7SourceBlock91RowsPart2Item0 : case7RowOk ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock91KeysPart2Item0 : decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock91RowsPart2Item1 : case7RowOk ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock91KeysPart2Item1 : decide (((91,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock91RowsPart2Item2 : case7RowOk ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock91KeysPart2Item2 : decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock91RowsPart2Item3 : case7RowOk ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock91KeysPart2Item3 : decide (((91,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock91RowsPart2 : case7RowsForBlock91Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock91Part2, List.all_cons, List.all_nil, case7SourceBlock91RowsPart2Item0, case7SourceBlock91RowsPart2Item1, case7SourceBlock91RowsPart2Item2, case7SourceBlock91RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock91KeysPart2 :
    case7RowsForBlock91Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock91KeysPart2Item0 (case7BoolAndTrue case7SourceBlock91KeysPart2Item1 (case7BoolAndTrue case7SourceBlock91KeysPart2Item2 (case7BoolAndTrue case7SourceBlock91KeysPart2Item3 rfl))))

theorem case7SourceBlock91RowsPart3Item0 : case7RowOk ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock91KeysPart3Item0 : decide (((91,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock91RowsPart3Item1 : case7RowOk ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock91KeysPart3Item1 : decide (((91,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock91RowsPart3Item2 : case7RowOk ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock91KeysPart3Item2 : decide (((91,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock91RowsPart3Item3 : case7RowOk ((91,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock91KeysPart3Item3 : decide (((91,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock91RowsPart3 : case7RowsForBlock91Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock91Part3, List.all_cons, List.all_nil, case7SourceBlock91RowsPart3Item0, case7SourceBlock91RowsPart3Item1, case7SourceBlock91RowsPart3Item2, case7SourceBlock91RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock91KeysPart3 :
    case7RowsForBlock91Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock91KeysPart3Item0 (case7BoolAndTrue case7SourceBlock91KeysPart3Item1 (case7BoolAndTrue case7SourceBlock91KeysPart3Item2 (case7BoolAndTrue case7SourceBlock91KeysPart3Item3 rfl))))

private theorem case7SourceBlock91RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry233.2) && ((sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 91) case7BEntry237.2)))) = true := by decide +kernel

theorem case7SourceBlock91RowsPart4Item0 : case7RowOk ((91,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart4Item0_batch).1).1)
theorem case7SourceBlock91KeysPart4Item0 : decide (((91,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock91RowsPart4Item1 : case7RowOk ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart4Item0_batch).1).2)
theorem case7SourceBlock91KeysPart4Item1 : decide (((91,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock91RowsPart4Item2 : case7RowOk ((91,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart4Item0_batch).2).1)
theorem case7SourceBlock91KeysPart4Item2 : decide (((91,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock91RowsPart4Item3 : case7RowOk ((91,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock91KeysPart4Item3 : decide (((91,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock91RowsPart4 : case7RowsForBlock91Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock91Part4, List.all_cons, List.all_nil, case7SourceBlock91RowsPart4Item0, case7SourceBlock91RowsPart4Item1, case7SourceBlock91RowsPart4Item2, case7SourceBlock91RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock91KeysPart4 :
    case7RowsForBlock91Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock91KeysPart4Item0 (case7BoolAndTrue case7SourceBlock91KeysPart4Item1 (case7BoolAndTrue case7SourceBlock91KeysPart4Item2 (case7BoolAndTrue case7SourceBlock91KeysPart4Item3 rfl))))

theorem case7SourceBlock91RowsPart5Item0 : case7RowOk ((91,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((91,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock91RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock91KeysPart5Item0 : decide (((91,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((91,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock91RowsPart5 : case7RowsForBlock91Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock91Part5, List.all_cons, List.all_nil, case7SourceBlock91RowsPart5Item0, Bool.true_and]

theorem case7SourceBlock91KeysPart5 :
    case7RowsForBlock91Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock91KeysPart5Item0 rfl)

theorem case7SourceBlock91Rows :
    case7RangeCheck case7ActualBlockRowsOK 91 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock91.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock91 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock91RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock91RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock91RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock91RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock91RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock91RowsPart0 p hp

theorem case7SourceBlock91Keys :
    case7RangeCheck case7ActualBlockKeysOK 91 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock91.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock91 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock91KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock91KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock91KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock91KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock91KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock91KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
