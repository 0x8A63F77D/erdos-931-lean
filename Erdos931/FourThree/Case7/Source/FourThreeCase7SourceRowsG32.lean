module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock107Enum :
    case7RangeCheck case7RowBlockCheck 107 1 = true :=
  case7BoundedRows_check 107 (by decide +kernel)

private theorem case7SourceBlock107RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock107RowsPart0Item0 : case7RowOk ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock107KeysPart0Item0 : decide (((107,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock107RowsPart0Item1 : case7RowOk ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock107KeysPart0Item1 : decide (((107,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock107RowsPart0Item2 : case7RowOk ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock107KeysPart0Item2 : decide (((107,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock107RowsPart0Item3 : case7RowOk ((107,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock107KeysPart0Item3 : decide (((107,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock107RowsPart0 : case7RowsForBlock107Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock107Part0, List.all_cons, List.all_nil, case7SourceBlock107RowsPart0Item0, case7SourceBlock107RowsPart0Item1, case7SourceBlock107RowsPart0Item2, case7SourceBlock107RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock107KeysPart0 :
    case7RowsForBlock107Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock107KeysPart0Item0 (case7BoolAndTrue case7SourceBlock107KeysPart0Item1 (case7BoolAndTrue case7SourceBlock107KeysPart0Item2 (case7BoolAndTrue case7SourceBlock107KeysPart0Item3 rfl))))

theorem case7SourceBlock107RowsPart1Item0 : case7RowOk ((107,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock107KeysPart1Item0 : decide (((107,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock107RowsPart1Item1 : case7RowOk ((107,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock107KeysPart1Item1 : decide (((107,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock107RowsPart1Item2 : case7RowOk ((107,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock107KeysPart1Item2 : decide (((107,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock107RowsPart1Item3 : case7RowOk ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock107KeysPart1Item3 : decide (((107,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock107RowsPart1 : case7RowsForBlock107Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock107Part1, List.all_cons, List.all_nil, case7SourceBlock107RowsPart1Item0, case7SourceBlock107RowsPart1Item1, case7SourceBlock107RowsPart1Item2, case7SourceBlock107RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock107KeysPart1 :
    case7RowsForBlock107Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock107KeysPart1Item0 (case7BoolAndTrue case7SourceBlock107KeysPart1Item1 (case7BoolAndTrue case7SourceBlock107KeysPart1Item2 (case7BoolAndTrue case7SourceBlock107KeysPart1Item3 rfl))))

private theorem case7SourceBlock107RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry234.2)) && ((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry236.2))) && (((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry238.2)) && ((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry240.2)))) = true := by decide +kernel

theorem case7SourceBlock107RowsPart2Item0 : case7RowOk ((107,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock107KeysPart2Item0 : decide (((107,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock107RowsPart2Item1 : case7RowOk ((107,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock107KeysPart2Item1 : decide (((107,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock107RowsPart2Item2 : case7RowOk ((107,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock107KeysPart2Item2 : decide (((107,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock107RowsPart2Item3 : case7RowOk ((107,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock107KeysPart2Item3 : decide (((107,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock107RowsPart2 : case7RowsForBlock107Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock107Part2, List.all_cons, List.all_nil, case7SourceBlock107RowsPart2Item0, case7SourceBlock107RowsPart2Item1, case7SourceBlock107RowsPart2Item2, case7SourceBlock107RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock107KeysPart2 :
    case7RowsForBlock107Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock107KeysPart2Item0 (case7BoolAndTrue case7SourceBlock107KeysPart2Item1 (case7BoolAndTrue case7SourceBlock107KeysPart2Item2 (case7BoolAndTrue case7SourceBlock107KeysPart2Item3 rfl))))

theorem case7SourceBlock107RowsPart3Item0 : case7RowOk ((107,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock107KeysPart3Item0 : decide (((107,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock107RowsPart3Item1 : case7RowOk ((107,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock107KeysPart3Item1 : decide (((107,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock107RowsPart3Item2 : case7RowOk ((107,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock107KeysPart3Item2 : decide (((107,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock107RowsPart3Item3 : case7RowOk ((107,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock107KeysPart3Item3 : decide (((107,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock107RowsPart3 : case7RowsForBlock107Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock107Part3, List.all_cons, List.all_nil, case7SourceBlock107RowsPart3Item0, case7SourceBlock107RowsPart3Item1, case7SourceBlock107RowsPart3Item2, case7SourceBlock107RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock107KeysPart3 :
    case7RowsForBlock107Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock107KeysPart3Item0 (case7BoolAndTrue case7SourceBlock107KeysPart3Item1 (case7BoolAndTrue case7SourceBlock107KeysPart3Item2 (case7BoolAndTrue case7SourceBlock107KeysPart3Item3 rfl))))

private theorem case7SourceBlock107RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry246.2) && ((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry253.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry254.2))) && (((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry263.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry255.2)) && ((sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry265.2) && (sparseRow (case7LookupBlock case7BlockCache 107) case7BEntry283.2)))) = true := by decide +kernel

theorem case7SourceBlock107RowsPart4Item0 : case7RowOk ((107,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart4Item0_batch).1).1)
theorem case7SourceBlock107KeysPart4Item0 : decide (((107,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock107RowsPart4Item1 : case7RowOk ((107,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock107KeysPart4Item1 : decide (((107,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock107RowsPart4Item2 : case7RowOk ((107,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock107KeysPart4Item2 : decide (((107,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock107RowsPart4Item3 : case7RowOk ((107,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock107KeysPart4Item3 : decide (((107,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock107RowsPart4 : case7RowsForBlock107Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock107Part4, List.all_cons, List.all_nil, case7SourceBlock107RowsPart4Item0, case7SourceBlock107RowsPart4Item1, case7SourceBlock107RowsPart4Item2, case7SourceBlock107RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock107KeysPart4 :
    case7RowsForBlock107Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock107KeysPart4Item0 (case7BoolAndTrue case7SourceBlock107KeysPart4Item1 (case7BoolAndTrue case7SourceBlock107KeysPart4Item2 (case7BoolAndTrue case7SourceBlock107KeysPart4Item3 rfl))))

theorem case7SourceBlock107RowsPart5Item0 : case7RowOk ((107,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock107KeysPart5Item0 : decide (((107,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock107RowsPart5Item1 : case7RowOk ((107,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock107KeysPart5Item1 : decide (((107,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock107RowsPart5Item2 : case7RowOk ((107,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((107,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock107RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock107KeysPart5Item2 : decide (((107,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((107,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283 (by decide))

theorem case7SourceBlock107RowsPart5 : case7RowsForBlock107Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock107Part5, List.all_cons, List.all_nil, case7SourceBlock107RowsPart5Item0, case7SourceBlock107RowsPart5Item1, case7SourceBlock107RowsPart5Item2, Bool.true_and]

theorem case7SourceBlock107KeysPart5 :
    case7RowsForBlock107Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((107,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock107KeysPart5Item0 (case7BoolAndTrue case7SourceBlock107KeysPart5Item1 (case7BoolAndTrue case7SourceBlock107KeysPart5Item2 rfl)))

theorem case7SourceBlock107Rows :
    case7RangeCheck case7ActualBlockRowsOK 107 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock107.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock107 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock107RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock107RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock107RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock107RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock107RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock107RowsPart0 p hp

theorem case7SourceBlock107Keys :
    case7RangeCheck case7ActualBlockKeysOK 107 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock107.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock107 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock107KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock107KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock107KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock107KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock107KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock107KeysPart0 p hp


theorem case7SourceBlock108Enum :
    case7RangeCheck case7RowBlockCheck 108 1 = true :=
  case7BoundedRows_check 108 (by decide +kernel)

private theorem case7SourceBlock108RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry171.2)) && ((sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry173.2)))) = true := by decide +kernel

theorem case7SourceBlock108RowsPart0Item0 : case7RowOk ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock108KeysPart0Item0 : decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock108RowsPart0Item1 : case7RowOk ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock108KeysPart0Item1 : decide (((108,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock108RowsPart0Item2 : case7RowOk ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock108KeysPart0Item2 : decide (((108,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock108RowsPart0Item3 : case7RowOk ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock108KeysPart0Item3 : decide (((108,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock108RowsPart0 : case7RowsForBlock108Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock108Part0, List.all_cons, List.all_nil, case7SourceBlock108RowsPart0Item0, case7SourceBlock108RowsPart0Item1, case7SourceBlock108RowsPart0Item2, case7SourceBlock108RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock108KeysPart0 :
    case7RowsForBlock108Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock108KeysPart0Item0 (case7BoolAndTrue case7SourceBlock108KeysPart0Item1 (case7BoolAndTrue case7SourceBlock108KeysPart0Item2 (case7BoolAndTrue case7SourceBlock108KeysPart0Item3 rfl))))

theorem case7SourceBlock108RowsPart1Item0 : case7RowOk ((108,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock108KeysPart1Item0 : decide (((108,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock108RowsPart1Item1 : case7RowOk ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock108KeysPart1Item1 : decide (((108,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock108RowsPart1Item2 : case7RowOk ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock108KeysPart1Item2 : decide (((108,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock108RowsPart1Item3 : case7RowOk ((108,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock108KeysPart1Item3 : decide (((108,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock108RowsPart1 : case7RowsForBlock108Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock108Part1, List.all_cons, List.all_nil, case7SourceBlock108RowsPart1Item0, case7SourceBlock108RowsPart1Item1, case7SourceBlock108RowsPart1Item2, case7SourceBlock108RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock108KeysPart1 :
    case7RowsForBlock108Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock108KeysPart1Item0 (case7BoolAndTrue case7SourceBlock108KeysPart1Item1 (case7BoolAndTrue case7SourceBlock108KeysPart1Item2 (case7BoolAndTrue case7SourceBlock108KeysPart1Item3 rfl))))

private theorem case7SourceBlock108RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry180.2) && ((sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 108) case7BEntry225.2))) = true := by decide +kernel

theorem case7SourceBlock108RowsPart2Item0 : case7RowOk ((108,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock108RowsPart2Item0_batch).1)
theorem case7SourceBlock108KeysPart2Item0 : decide (((108,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock108RowsPart2Item1 : case7RowOk ((108,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart2Item0_batch).2).1)
theorem case7SourceBlock108KeysPart2Item1 : decide (((108,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock108RowsPart2Item2 : case7RowOk ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock108RowsPart2Item0_batch).2).2)
theorem case7SourceBlock108KeysPart2Item2 : decide (((108,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock108RowsPart2 : case7RowsForBlock108Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock108Part2, List.all_cons, List.all_nil, case7SourceBlock108RowsPart2Item0, case7SourceBlock108RowsPart2Item1, case7SourceBlock108RowsPart2Item2, Bool.true_and]

theorem case7SourceBlock108KeysPart2 :
    case7RowsForBlock108Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((108,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock108KeysPart2Item0 (case7BoolAndTrue case7SourceBlock108KeysPart2Item1 (case7BoolAndTrue case7SourceBlock108KeysPart2Item2 rfl)))

theorem case7SourceBlock108Rows :
    case7RangeCheck case7ActualBlockRowsOK 108 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock108.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock108 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock108RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock108RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock108RowsPart0 p hp

theorem case7SourceBlock108Keys :
    case7RangeCheck case7ActualBlockKeysOK 108 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock108.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock108 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock108KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock108KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock108KeysPart0 p hp


theorem case7SourceBlock109Enum :
    case7RangeCheck case7RowBlockCheck 109 1 = true :=
  case7BoundedRows_check 109 (by decide +kernel)

private theorem case7SourceBlock109RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 109) case7BEntry160.2) && ((sparseRow (case7LookupBlock case7BlockCache 109) case7BEntry161.2) && (sparseRow (case7LookupBlock case7BlockCache 109) case7BEntry162.2))) && ((sparseRow (case7LookupBlock case7BlockCache 109) case7BEntry171.2) && ((sparseRow (case7LookupBlock case7BlockCache 109) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 109) case7BEntry226.2)))) = true := by decide +kernel

theorem case7SourceBlock109RowsPart0Item0 : case7RowOk ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock109RowsPart0Item0_batch).1).1)
theorem case7SourceBlock109KeysPart0Item0 : decide (((109,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock109RowsPart0Item1 : case7RowOk ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock109RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock109KeysPart0Item1 : decide (((109,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock109RowsPart0Item2 : case7RowOk ((109,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((109,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock109RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock109KeysPart0Item2 : decide (((109,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((109,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock109RowsPart0Item3 : case7RowOk ((109,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((109,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock109RowsPart0Item0_batch).2).1)
theorem case7SourceBlock109KeysPart0Item3 : decide (((109,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((109,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock109RowsPart0 : case7RowsForBlock109Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock109Part0, List.all_cons, List.all_nil, case7SourceBlock109RowsPart0Item0, case7SourceBlock109RowsPart0Item1, case7SourceBlock109RowsPart0Item2, case7SourceBlock109RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock109KeysPart0 :
    case7RowsForBlock109Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((109,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((109,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((109,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((109,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock109KeysPart0Item0 (case7BoolAndTrue case7SourceBlock109KeysPart0Item1 (case7BoolAndTrue case7SourceBlock109KeysPart0Item2 (case7BoolAndTrue case7SourceBlock109KeysPart0Item3 rfl))))

theorem case7SourceBlock109RowsPart1Item0 : case7RowOk ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock109RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock109KeysPart1Item0 : decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock109RowsPart1Item1 : case7RowOk ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock109RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock109KeysPart1Item1 : decide (((109,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock109RowsPart1 : case7RowsForBlock109Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock109Part1, List.all_cons, List.all_nil, case7SourceBlock109RowsPart1Item0, case7SourceBlock109RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock109KeysPart1 :
    case7RowsForBlock109Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock109KeysPart1Item0 (case7BoolAndTrue case7SourceBlock109KeysPart1Item1 rfl))

theorem case7SourceBlock109Rows :
    case7RangeCheck case7ActualBlockRowsOK 109 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock109.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock109 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock109RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock109RowsPart0 p hp

theorem case7SourceBlock109Keys :
    case7RangeCheck case7ActualBlockKeysOK 109 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock109.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock109 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock109KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock109KeysPart0 p hp


theorem case7SourceBlock110Enum :
    case7RangeCheck case7RowBlockCheck 110 1 = true :=
  case7BoundedRows_check 110 (by decide +kernel)

private theorem case7SourceBlock110RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 110) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 110) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 110) case7BEntry226.2) && ((sparseRow (case7LookupBlock case7BlockCache 110) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 110) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock110RowsPart0Item0 : case7RowOk ((110,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((110,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock110RowsPart0Item0_batch).1).1)
theorem case7SourceBlock110KeysPart0Item0 : decide (((110,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((110,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock110RowsPart0Item1 : case7RowOk ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock110RowsPart0Item0_batch).1).2)
theorem case7SourceBlock110KeysPart0Item1 : decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock110RowsPart0Item2 : case7RowOk ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock110RowsPart0Item0_batch).2).1)
theorem case7SourceBlock110KeysPart0Item2 : decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock110RowsPart0Item3 : case7RowOk ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock110RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock110KeysPart0Item3 : decide (((110,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock110RowsPart0 : case7RowsForBlock110Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock110Part0, List.all_cons, List.all_nil, case7SourceBlock110RowsPart0Item0, case7SourceBlock110RowsPart0Item1, case7SourceBlock110RowsPart0Item2, case7SourceBlock110RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock110KeysPart0 :
    case7RowsForBlock110Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock110KeysPart0Item0 (case7BoolAndTrue case7SourceBlock110KeysPart0Item1 (case7BoolAndTrue case7SourceBlock110KeysPart0Item2 (case7BoolAndTrue case7SourceBlock110KeysPart0Item3 rfl))))

theorem case7SourceBlock110RowsPart1Item0 : case7RowOk ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock110RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock110KeysPart1Item0 : decide (((110,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock110RowsPart1 : case7RowsForBlock110Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock110Part1, List.all_cons, List.all_nil, case7SourceBlock110RowsPart1Item0, Bool.true_and]

theorem case7SourceBlock110KeysPart1 :
    case7RowsForBlock110Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock110KeysPart1Item0 rfl)

theorem case7SourceBlock110Rows :
    case7RangeCheck case7ActualBlockRowsOK 110 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock110.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock110 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock110RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock110RowsPart0 p hp

theorem case7SourceBlock110Keys :
    case7RangeCheck case7ActualBlockKeysOK 110 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock110.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock110 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock110KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock110KeysPart0 p hp


theorem case7SourceBlock111Enum :
    case7RangeCheck case7RowBlockCheck 111 1 = true :=
  case7BoundedRows_check 111 (by decide +kernel)

private theorem case7SourceBlock111RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 111) case7BEntry225.2) && ((sparseRow (case7LookupBlock case7BlockCache 111) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 111) case7BEntry227.2))) && ((sparseRow (case7LookupBlock case7BlockCache 111) case7BEntry228.2) && ((sparseRow (case7LookupBlock case7BlockCache 111) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 111) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock111RowsPart0Item0 : case7RowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock111RowsPart0Item0_batch).1).1)
theorem case7SourceBlock111KeysPart0Item0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock111RowsPart0Item1 : case7RowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock111RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock111KeysPart0Item1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock111RowsPart0Item2 : case7RowOk ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock111RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock111KeysPart0Item2 : decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock111RowsPart0Item3 : case7RowOk ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock111RowsPart0Item0_batch).2).1)
theorem case7SourceBlock111KeysPart0Item3 : decide (((111,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock111RowsPart0 : case7RowsForBlock111Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock111Part0, List.all_cons, List.all_nil, case7SourceBlock111RowsPart0Item0, case7SourceBlock111RowsPart0Item1, case7SourceBlock111RowsPart0Item2, case7SourceBlock111RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock111KeysPart0 :
    case7RowsForBlock111Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock111KeysPart0Item0 (case7BoolAndTrue case7SourceBlock111KeysPart0Item1 (case7BoolAndTrue case7SourceBlock111KeysPart0Item2 (case7BoolAndTrue case7SourceBlock111KeysPart0Item3 rfl))))

theorem case7SourceBlock111RowsPart1Item0 : case7RowOk ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock111RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock111KeysPart1Item0 : decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock111RowsPart1Item1 : case7RowOk ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock111RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock111KeysPart1Item1 : decide (((111,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock111RowsPart1 : case7RowsForBlock111Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock111Part1, List.all_cons, List.all_nil, case7SourceBlock111RowsPart1Item0, case7SourceBlock111RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock111KeysPart1 :
    case7RowsForBlock111Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock111KeysPart1Item0 (case7BoolAndTrue case7SourceBlock111KeysPart1Item1 rfl))

theorem case7SourceBlock111Rows :
    case7RangeCheck case7ActualBlockRowsOK 111 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock111.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock111 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock111RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock111RowsPart0 p hp

theorem case7SourceBlock111Keys :
    case7RangeCheck case7ActualBlockKeysOK 111 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock111.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock111 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock111KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock111KeysPart0 p hp


theorem case7SourceBlock112Enum :
    case7RangeCheck case7RowBlockCheck 112 1 = true :=
  case7BoundedRows_check 112 (by decide +kernel)

private theorem case7SourceBlock112RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry234.2)))) = true := by decide +kernel

theorem case7SourceBlock112RowsPart0Item0 : case7RowOk ((112,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock112KeysPart0Item0 : decide (((112,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock112RowsPart0Item1 : case7RowOk ((112,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock112KeysPart0Item1 : decide (((112,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock112RowsPart0Item2 : case7RowOk ((112,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock112KeysPart0Item2 : decide (((112,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock112RowsPart0Item3 : case7RowOk ((112,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock112KeysPart0Item3 : decide (((112,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock112RowsPart0 : case7RowsForBlock112Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock112Part0, List.all_cons, List.all_nil, case7SourceBlock112RowsPart0Item0, case7SourceBlock112RowsPart0Item1, case7SourceBlock112RowsPart0Item2, case7SourceBlock112RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock112KeysPart0 :
    case7RowsForBlock112Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock112KeysPart0Item0 (case7BoolAndTrue case7SourceBlock112KeysPart0Item1 (case7BoolAndTrue case7SourceBlock112KeysPart0Item2 (case7BoolAndTrue case7SourceBlock112KeysPart0Item3 rfl))))

theorem case7SourceBlock112RowsPart1Item0 : case7RowOk ((112,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock112KeysPart1Item0 : decide (((112,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock112RowsPart1Item1 : case7RowOk ((112,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock112KeysPart1Item1 : decide (((112,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock112RowsPart1Item2 : case7RowOk ((112,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock112KeysPart1Item2 : decide (((112,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock112RowsPart1Item3 : case7RowOk ((112,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock112RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock112KeysPart1Item3 : decide (((112,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock112RowsPart1 : case7RowsForBlock112Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock112Part1, List.all_cons, List.all_nil, case7SourceBlock112RowsPart1Item0, case7SourceBlock112RowsPart1Item1, case7SourceBlock112RowsPart1Item2, case7SourceBlock112RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock112KeysPart1 :
    case7RowsForBlock112Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock112KeysPart1Item0 (case7BoolAndTrue case7SourceBlock112KeysPart1Item1 (case7BoolAndTrue case7SourceBlock112KeysPart1Item2 (case7BoolAndTrue case7SourceBlock112KeysPart1Item3 rfl))))

private theorem case7SourceBlock112RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 112) case7BEntry246.2)) = true := by decide +kernel

theorem case7SourceBlock112RowsPart2Item0 : case7RowOk ((112,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock112RowsPart2Item0_batch).1)
theorem case7SourceBlock112KeysPart2Item0 : decide (((112,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock112RowsPart2Item1 : case7RowOk ((112,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((112,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock112RowsPart2Item0_batch).2)
theorem case7SourceBlock112KeysPart2Item1 : decide (((112,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((112,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock112RowsPart2 : case7RowsForBlock112Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock112Part2, List.all_cons, List.all_nil, case7SourceBlock112RowsPart2Item0, case7SourceBlock112RowsPart2Item1, Bool.true_and]

theorem case7SourceBlock112KeysPart2 :
    case7RowsForBlock112Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((112,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock112KeysPart2Item0 (case7BoolAndTrue case7SourceBlock112KeysPart2Item1 rfl))

theorem case7SourceBlock112Rows :
    case7RangeCheck case7ActualBlockRowsOK 112 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock112.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock112 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock112RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock112RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock112RowsPart0 p hp

theorem case7SourceBlock112Keys :
    case7RangeCheck case7ActualBlockKeysOK 112 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock112.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock112 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock112KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock112KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock112KeysPart0 p hp


theorem case7SourceBlock113Enum :
    case7RangeCheck case7RowBlockCheck 113 1 = true :=
  case7BoundedRows_check 113 (by decide +kernel)

private theorem case7SourceBlock113RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock113RowsPart0Item0 : case7RowOk ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock113KeysPart0Item0 : decide (((113,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock113RowsPart0Item1 : case7RowOk ((113,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock113KeysPart0Item1 : decide (((113,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock113RowsPart0Item2 : case7RowOk ((113,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock113KeysPart0Item2 : decide (((113,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock113RowsPart0Item3 : case7RowOk ((113,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock113KeysPart0Item3 : decide (((113,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock113RowsPart0 : case7RowsForBlock113Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock113Part0, List.all_cons, List.all_nil, case7SourceBlock113RowsPart0Item0, case7SourceBlock113RowsPart0Item1, case7SourceBlock113RowsPart0Item2, case7SourceBlock113RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock113KeysPart0 :
    case7RowsForBlock113Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock113KeysPart0Item0 (case7BoolAndTrue case7SourceBlock113KeysPart0Item1 (case7BoolAndTrue case7SourceBlock113KeysPart0Item2 (case7BoolAndTrue case7SourceBlock113KeysPart0Item3 rfl))))

theorem case7SourceBlock113RowsPart1Item0 : case7RowOk ((113,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock113KeysPart1Item0 : decide (((113,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock113RowsPart1Item1 : case7RowOk ((113,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock113KeysPart1Item1 : decide (((113,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock113RowsPart1Item2 : case7RowOk ((113,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock113KeysPart1Item2 : decide (((113,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock113RowsPart1Item3 : case7RowOk ((113,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock113KeysPart1Item3 : decide (((113,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock113RowsPart1 : case7RowsForBlock113Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock113Part1, List.all_cons, List.all_nil, case7SourceBlock113RowsPart1Item0, case7SourceBlock113RowsPart1Item1, case7SourceBlock113RowsPart1Item2, case7SourceBlock113RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock113KeysPart1 :
    case7RowsForBlock113Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock113KeysPart1Item0 (case7BoolAndTrue case7SourceBlock113KeysPart1Item1 (case7BoolAndTrue case7SourceBlock113KeysPart1Item2 (case7BoolAndTrue case7SourceBlock113KeysPart1Item3 rfl))))

private theorem case7SourceBlock113RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry235.2)) && ((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry238.2))) && (((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry253.2)) && ((sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 113) case7BEntry255.2)))) = true := by decide +kernel

theorem case7SourceBlock113RowsPart2Item0 : case7RowOk ((113,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock113KeysPart2Item0 : decide (((113,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock113RowsPart2Item1 : case7RowOk ((113,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock113KeysPart2Item1 : decide (((113,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock113RowsPart2Item2 : case7RowOk ((113,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock113KeysPart2Item2 : decide (((113,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock113RowsPart2Item3 : case7RowOk ((113,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock113KeysPart2Item3 : decide (((113,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock113RowsPart2 : case7RowsForBlock113Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock113Part2, List.all_cons, List.all_nil, case7SourceBlock113RowsPart2Item0, case7SourceBlock113RowsPart2Item1, case7SourceBlock113RowsPart2Item2, case7SourceBlock113RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock113KeysPart2 :
    case7RowsForBlock113Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock113KeysPart2Item0 (case7BoolAndTrue case7SourceBlock113KeysPart2Item1 (case7BoolAndTrue case7SourceBlock113KeysPart2Item2 (case7BoolAndTrue case7SourceBlock113KeysPart2Item3 rfl))))

theorem case7SourceBlock113RowsPart3Item0 : case7RowOk ((113,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock113KeysPart3Item0 : decide (((113,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock113RowsPart3Item1 : case7RowOk ((113,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock113KeysPart3Item1 : decide (((113,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock113RowsPart3Item2 : case7RowOk ((113,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock113KeysPart3Item2 : decide (((113,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock113RowsPart3Item3 : case7RowOk ((113,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((113,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock113RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock113KeysPart3Item3 : decide (((113,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((113,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock113RowsPart3 : case7RowsForBlock113Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock113Part3, List.all_cons, List.all_nil, case7SourceBlock113RowsPart3Item0, case7SourceBlock113RowsPart3Item1, case7SourceBlock113RowsPart3Item2, case7SourceBlock113RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock113KeysPart3 :
    case7RowsForBlock113Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((113,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock113KeysPart3Item0 (case7BoolAndTrue case7SourceBlock113KeysPart3Item1 (case7BoolAndTrue case7SourceBlock113KeysPart3Item2 (case7BoolAndTrue case7SourceBlock113KeysPart3Item3 rfl))))

theorem case7SourceBlock113Rows :
    case7RangeCheck case7ActualBlockRowsOK 113 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock113.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock113 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock113RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock113RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock113RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock113RowsPart0 p hp

theorem case7SourceBlock113Keys :
    case7RangeCheck case7ActualBlockKeysOK 113 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock113.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock113 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock113KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock113KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock113KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock113KeysPart0 p hp


theorem case7SourceBlock114Enum :
    case7RangeCheck case7RowBlockCheck 114 1 = true :=
  case7BoundedRows_check 114 (by decide +kernel)

private theorem case7SourceBlock114RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 114) case7BEntry160.2) && ((sparseRow (case7LookupBlock case7BlockCache 114) case7BEntry161.2) && (sparseRow (case7LookupBlock case7BlockCache 114) case7BEntry162.2))) && ((sparseRow (case7LookupBlock case7BlockCache 114) case7BEntry163.2) && ((sparseRow (case7LookupBlock case7BlockCache 114) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 114) case7BEntry172.2)))) = true := by decide +kernel

theorem case7SourceBlock114RowsPart0Item0 : case7RowOk ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock114RowsPart0Item0_batch).1).1)
theorem case7SourceBlock114KeysPart0Item0 : decide (((114,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock114RowsPart0Item1 : case7RowOk ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock114RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock114KeysPart0Item1 : decide (((114,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock114RowsPart0Item2 : case7RowOk ((114,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((114,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock114RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock114KeysPart0Item2 : decide (((114,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((114,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock114RowsPart0Item3 : case7RowOk ((114,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((114,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock114RowsPart0Item0_batch).2).1)
theorem case7SourceBlock114KeysPart0Item3 : decide (((114,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((114,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock114RowsPart0 : case7RowsForBlock114Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock114Part0, List.all_cons, List.all_nil, case7SourceBlock114RowsPart0Item0, case7SourceBlock114RowsPart0Item1, case7SourceBlock114RowsPart0Item2, case7SourceBlock114RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock114KeysPart0 :
    case7RowsForBlock114Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((114,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock114KeysPart0Item0 (case7BoolAndTrue case7SourceBlock114KeysPart0Item1 (case7BoolAndTrue case7SourceBlock114KeysPart0Item2 (case7BoolAndTrue case7SourceBlock114KeysPart0Item3 rfl))))

theorem case7SourceBlock114RowsPart1Item0 : case7RowOk ((114,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((114,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock114RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock114KeysPart1Item0 : decide (((114,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((114,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock114RowsPart1Item1 : case7RowOk ((114,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((114,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock114RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock114KeysPart1Item1 : decide (((114,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((114,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock114RowsPart1 : case7RowsForBlock114Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock114Part1, List.all_cons, List.all_nil, case7SourceBlock114RowsPart1Item0, case7SourceBlock114RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock114KeysPart1 :
    case7RowsForBlock114Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((114,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock114KeysPart1Item0 (case7BoolAndTrue case7SourceBlock114KeysPart1Item1 rfl))

theorem case7SourceBlock114Rows :
    case7RangeCheck case7ActualBlockRowsOK 114 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock114.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock114 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock114RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock114RowsPart0 p hp

theorem case7SourceBlock114Keys :
    case7RangeCheck case7ActualBlockKeysOK 114 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock114.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock114 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock114KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock114KeysPart0 p hp


theorem case7SourceBlock115Enum :
    case7RangeCheck case7RowBlockCheck 115 1 = true :=
  case7BoundedRows_check 115 (by decide +kernel)

private theorem case7SourceBlock115RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 115) case7BEntry160.2) && ((sparseRow (case7LookupBlock case7BlockCache 115) case7BEntry161.2) && (sparseRow (case7LookupBlock case7BlockCache 115) case7BEntry225.2))) = true := by decide +kernel

theorem case7SourceBlock115RowsPart0Item0 : case7RowOk ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock115RowsPart0Item0_batch).1)
theorem case7SourceBlock115KeysPart0Item0 : decide (((115,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock115RowsPart0Item1 : case7RowOk ((115,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((115,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock115RowsPart0Item0_batch).2).1)
theorem case7SourceBlock115KeysPart0Item1 : decide (((115,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((115,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock115RowsPart0Item2 : case7RowOk ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock115RowsPart0Item0_batch).2).2)
theorem case7SourceBlock115KeysPart0Item2 : decide (((115,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock115RowsPart0 : case7RowsForBlock115Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock115Part0, List.all_cons, List.all_nil, case7SourceBlock115RowsPart0Item0, case7SourceBlock115RowsPart0Item1, case7SourceBlock115RowsPart0Item2, Bool.true_and]

theorem case7SourceBlock115KeysPart0 :
    case7RowsForBlock115Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((115,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((115,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((115,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock115KeysPart0Item0 (case7BoolAndTrue case7SourceBlock115KeysPart0Item1 (case7BoolAndTrue case7SourceBlock115KeysPart0Item2 rfl)))

theorem case7SourceBlock115Rows :
    case7RangeCheck case7ActualBlockRowsOK 115 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock115.all case7RowOk) = true
  exact case7SourceBlock115RowsPart0

theorem case7SourceBlock115Keys :
    case7RangeCheck case7ActualBlockKeysOK 115 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock115.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock115KeysPart0


theorem case7SourceBlock116Enum :
    case7RangeCheck case7RowBlockCheck 116 1 = true :=
  case7BoundedRows_check 116 (by decide +kernel)

private theorem case7SourceBlock116RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 116) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 116) case7BEntry226.2)) = true := by decide +kernel

theorem case7SourceBlock116RowsPart0Item0 : case7RowOk ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock116RowsPart0Item0_batch).1)
theorem case7SourceBlock116KeysPart0Item0 : decide (((116,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock116RowsPart0Item1 : case7RowOk ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock116RowsPart0Item0_batch).2)
theorem case7SourceBlock116KeysPart0Item1 : decide (((116,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock116RowsPart0 : case7RowsForBlock116Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock116Part0, List.all_cons, List.all_nil, case7SourceBlock116RowsPart0Item0, case7SourceBlock116RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock116KeysPart0 :
    case7RowsForBlock116Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((116,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((116,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock116KeysPart0Item0 (case7BoolAndTrue case7SourceBlock116KeysPart0Item1 rfl))

theorem case7SourceBlock116Rows :
    case7RangeCheck case7ActualBlockRowsOK 116 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock116.all case7RowOk) = true
  exact case7SourceBlock116RowsPart0

theorem case7SourceBlock116Keys :
    case7RangeCheck case7ActualBlockKeysOK 116 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock116.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock116KeysPart0


theorem case7SourceBlock117Enum :
    case7RangeCheck case7RowBlockCheck 117 1 = true :=
  case7BoundedRows_check 117 (by decide +kernel)

private theorem case7SourceBlock117RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 117) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 117) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 117) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 117) case7BEntry232.2))) = true := by decide +kernel

theorem case7SourceBlock117RowsPart0Item0 : case7RowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock117RowsPart0Item0_batch).1).1)
theorem case7SourceBlock117KeysPart0Item0 : decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock117RowsPart0Item1 : case7RowOk ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock117RowsPart0Item0_batch).1).2)
theorem case7SourceBlock117KeysPart0Item1 : decide (((117,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock117RowsPart0Item2 : case7RowOk ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock117RowsPart0Item0_batch).2).1)
theorem case7SourceBlock117KeysPart0Item2 : decide (((117,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock117RowsPart0Item3 : case7RowOk ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock117RowsPart0Item0_batch).2).2)
theorem case7SourceBlock117KeysPart0Item3 : decide (((117,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock117RowsPart0 : case7RowsForBlock117Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock117Part0, List.all_cons, List.all_nil, case7SourceBlock117RowsPart0Item0, case7SourceBlock117RowsPart0Item1, case7SourceBlock117RowsPart0Item2, case7SourceBlock117RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock117KeysPart0 :
    case7RowsForBlock117Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock117KeysPart0Item0 (case7BoolAndTrue case7SourceBlock117KeysPart0Item1 (case7BoolAndTrue case7SourceBlock117KeysPart0Item2 (case7BoolAndTrue case7SourceBlock117KeysPart0Item3 rfl))))

theorem case7SourceBlock117Rows :
    case7RangeCheck case7ActualBlockRowsOK 117 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock117.all case7RowOk) = true
  exact case7SourceBlock117RowsPart0

theorem case7SourceBlock117Keys :
    case7RangeCheck case7ActualBlockKeysOK 117 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock117.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock117KeysPart0


theorem case7SourceBlock118Enum :
    case7RangeCheck case7RowBlockCheck 118 1 = true :=
  case7BoundedRows_check 118 (by decide +kernel)

private theorem case7SourceBlock118RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 118) case7BEntry225.2) && ((sparseRow (case7LookupBlock case7BlockCache 118) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 118) case7BEntry227.2))) && ((sparseRow (case7LookupBlock case7BlockCache 118) case7BEntry228.2) && ((sparseRow (case7LookupBlock case7BlockCache 118) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 118) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock118RowsPart0Item0 : case7RowOk ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock118RowsPart0Item0_batch).1).1)
theorem case7SourceBlock118KeysPart0Item0 : decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock118RowsPart0Item1 : case7RowOk ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock118RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock118KeysPart0Item1 : decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock118RowsPart0Item2 : case7RowOk ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock118RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock118KeysPart0Item2 : decide (((118,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock118RowsPart0Item3 : case7RowOk ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock118RowsPart0Item0_batch).2).1)
theorem case7SourceBlock118KeysPart0Item3 : decide (((118,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock118RowsPart0 : case7RowsForBlock118Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock118Part0, List.all_cons, List.all_nil, case7SourceBlock118RowsPart0Item0, case7SourceBlock118RowsPart0Item1, case7SourceBlock118RowsPart0Item2, case7SourceBlock118RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock118KeysPart0 :
    case7RowsForBlock118Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock118KeysPart0Item0 (case7BoolAndTrue case7SourceBlock118KeysPart0Item1 (case7BoolAndTrue case7SourceBlock118KeysPart0Item2 (case7BoolAndTrue case7SourceBlock118KeysPart0Item3 rfl))))

theorem case7SourceBlock118RowsPart1Item0 : case7RowOk ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock118RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock118KeysPart1Item0 : decide (((118,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock118RowsPart1Item1 : case7RowOk ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock118RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock118KeysPart1Item1 : decide (((118,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock118RowsPart1 : case7RowsForBlock118Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock118Part1, List.all_cons, List.all_nil, case7SourceBlock118RowsPart1Item0, case7SourceBlock118RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock118KeysPart1 :
    case7RowsForBlock118Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock118KeysPart1Item0 (case7BoolAndTrue case7SourceBlock118KeysPart1Item1 rfl))

theorem case7SourceBlock118Rows :
    case7RangeCheck case7ActualBlockRowsOK 118 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock118.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock118 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock118RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock118RowsPart0 p hp

theorem case7SourceBlock118Keys :
    case7RangeCheck case7ActualBlockKeysOK 118 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock118.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock118 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock118KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock118KeysPart0 p hp


theorem case7SourceBlock119Enum :
    case7RangeCheck case7RowBlockCheck 119 1 = true :=
  case7BoundedRows_check 119 (by decide +kernel)

private theorem case7SourceBlock119RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry234.2)))) = true := by decide +kernel

theorem case7SourceBlock119RowsPart0Item0 : case7RowOk ((119,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock119KeysPart0Item0 : decide (((119,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock119RowsPart0Item1 : case7RowOk ((119,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock119KeysPart0Item1 : decide (((119,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock119RowsPart0Item2 : case7RowOk ((119,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock119KeysPart0Item2 : decide (((119,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock119RowsPart0Item3 : case7RowOk ((119,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock119KeysPart0Item3 : decide (((119,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock119RowsPart0 : case7RowsForBlock119Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock119Part0, List.all_cons, List.all_nil, case7SourceBlock119RowsPart0Item0, case7SourceBlock119RowsPart0Item1, case7SourceBlock119RowsPart0Item2, case7SourceBlock119RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock119KeysPart0 :
    case7RowsForBlock119Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock119KeysPart0Item0 (case7BoolAndTrue case7SourceBlock119KeysPart0Item1 (case7BoolAndTrue case7SourceBlock119KeysPart0Item2 (case7BoolAndTrue case7SourceBlock119KeysPart0Item3 rfl))))

theorem case7SourceBlock119RowsPart1Item0 : case7RowOk ((119,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock119KeysPart1Item0 : decide (((119,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock119RowsPart1Item1 : case7RowOk ((119,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock119KeysPart1Item1 : decide (((119,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock119RowsPart1Item2 : case7RowOk ((119,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock119KeysPart1Item2 : decide (((119,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock119RowsPart1Item3 : case7RowOk ((119,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock119KeysPart1Item3 : decide (((119,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock119RowsPart1 : case7RowsForBlock119Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock119Part1, List.all_cons, List.all_nil, case7SourceBlock119RowsPart1Item0, case7SourceBlock119RowsPart1Item1, case7SourceBlock119RowsPart1Item2, case7SourceBlock119RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock119KeysPart1 :
    case7RowsForBlock119Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock119KeysPart1Item0 (case7BoolAndTrue case7SourceBlock119KeysPart1Item1 (case7BoolAndTrue case7SourceBlock119KeysPart1Item2 (case7BoolAndTrue case7SourceBlock119KeysPart1Item3 rfl))))

private theorem case7SourceBlock119RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry237.2) && ((sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 119) case7BEntry253.2))) = true := by decide +kernel

theorem case7SourceBlock119RowsPart2Item0 : case7RowOk ((119,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock119RowsPart2Item0_batch).1)
theorem case7SourceBlock119KeysPart2Item0 : decide (((119,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock119RowsPart2Item1 : case7RowOk ((119,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart2Item0_batch).2).1)
theorem case7SourceBlock119KeysPart2Item1 : decide (((119,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock119RowsPart2Item2 : case7RowOk ((119,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((119,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock119RowsPart2Item0_batch).2).2)
theorem case7SourceBlock119KeysPart2Item2 : decide (((119,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((119,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock119RowsPart2 : case7RowsForBlock119Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock119Part2, List.all_cons, List.all_nil, case7SourceBlock119RowsPart2Item0, case7SourceBlock119RowsPart2Item1, case7SourceBlock119RowsPart2Item2, Bool.true_and]

theorem case7SourceBlock119KeysPart2 :
    case7RowsForBlock119Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((119,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock119KeysPart2Item0 (case7BoolAndTrue case7SourceBlock119KeysPart2Item1 (case7BoolAndTrue case7SourceBlock119KeysPart2Item2 rfl)))

theorem case7SourceBlock119Rows :
    case7RangeCheck case7ActualBlockRowsOK 119 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock119.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock119 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock119RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock119RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock119RowsPart0 p hp

theorem case7SourceBlock119Keys :
    case7RangeCheck case7ActualBlockKeysOK 119 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock119.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock119 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock119KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock119KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock119KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
