module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock92Enum :
    case7RangeCheck case7RowBlockCheck 92 1 = true :=
  case7BoundedRows_check 92 (by decide +kernel)

private theorem case7SourceBlock92RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry172.2)) && ((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry226.2)))) = true := by decide +kernel

theorem case7SourceBlock92RowsPart0Item0 : case7RowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock92KeysPart0Item0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock92RowsPart0Item1 : case7RowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock92KeysPart0Item1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock92RowsPart0Item2 : case7RowOk ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock92KeysPart0Item2 : decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock92RowsPart0Item3 : case7RowOk ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock92KeysPart0Item3 : decide (((92,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock92RowsPart0 : case7RowsForBlock92Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock92Part0, List.all_cons, List.all_nil, case7SourceBlock92RowsPart0Item0, case7SourceBlock92RowsPart0Item1, case7SourceBlock92RowsPart0Item2, case7SourceBlock92RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock92KeysPart0 :
    case7RowsForBlock92Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock92KeysPart0Item0 (case7BoolAndTrue case7SourceBlock92KeysPart0Item1 (case7BoolAndTrue case7SourceBlock92KeysPart0Item2 (case7BoolAndTrue case7SourceBlock92KeysPart0Item3 rfl))))

theorem case7SourceBlock92RowsPart1Item0 : case7RowOk ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock92KeysPart1Item0 : decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock92RowsPart1Item1 : case7RowOk ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock92KeysPart1Item1 : decide (((92,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock92RowsPart1Item2 : case7RowOk ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock92KeysPart1Item2 : decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock92RowsPart1Item3 : case7RowOk ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock92KeysPart1Item3 : decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock92RowsPart1 : case7RowsForBlock92Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock92Part1, List.all_cons, List.all_nil, case7SourceBlock92RowsPart1Item0, case7SourceBlock92RowsPart1Item1, case7SourceBlock92RowsPart1Item2, case7SourceBlock92RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock92KeysPart1 :
    case7RowsForBlock92Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock92KeysPart1Item0 (case7BoolAndTrue case7SourceBlock92KeysPart1Item1 (case7BoolAndTrue case7SourceBlock92KeysPart1Item2 (case7BoolAndTrue case7SourceBlock92KeysPart1Item3 rfl))))

private theorem case7SourceBlock92RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry228.2)) && ((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry230.2))) && (((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry233.2)) && ((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry235.2)))) = true := by decide +kernel

theorem case7SourceBlock92RowsPart2Item0 : case7RowOk ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock92KeysPart2Item0 : decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock92RowsPart2Item1 : case7RowOk ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock92KeysPart2Item1 : decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock92RowsPart2Item2 : case7RowOk ((92,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock92KeysPart2Item2 : decide (((92,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock92RowsPart2Item3 : case7RowOk ((92,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock92KeysPart2Item3 : decide (((92,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock92RowsPart2 : case7RowsForBlock92Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock92Part2, List.all_cons, List.all_nil, case7SourceBlock92RowsPart2Item0, case7SourceBlock92RowsPart2Item1, case7SourceBlock92RowsPart2Item2, case7SourceBlock92RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock92KeysPart2 :
    case7RowsForBlock92Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock92KeysPart2Item0 (case7BoolAndTrue case7SourceBlock92KeysPart2Item1 (case7BoolAndTrue case7SourceBlock92KeysPart2Item2 (case7BoolAndTrue case7SourceBlock92KeysPart2Item3 rfl))))

theorem case7SourceBlock92RowsPart3Item0 : case7RowOk ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock92KeysPart3Item0 : decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock92RowsPart3Item1 : case7RowOk ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock92KeysPart3Item1 : decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock92RowsPart3Item2 : case7RowOk ((92,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock92KeysPart3Item2 : decide (((92,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock92RowsPart3Item3 : case7RowOk ((92,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock92RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock92KeysPart3Item3 : decide (((92,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock92RowsPart3 : case7RowsForBlock92Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock92Part3, List.all_cons, List.all_nil, case7SourceBlock92RowsPart3Item0, case7SourceBlock92RowsPart3Item1, case7SourceBlock92RowsPart3Item2, case7SourceBlock92RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock92KeysPart3 :
    case7RowsForBlock92Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock92KeysPart3Item0 (case7BoolAndTrue case7SourceBlock92KeysPart3Item1 (case7BoolAndTrue case7SourceBlock92KeysPart3Item2 (case7BoolAndTrue case7SourceBlock92KeysPart3Item3 rfl))))

private theorem case7SourceBlock92RowsPart4Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 92) case7BEntry238.2)) = true := by decide +kernel

theorem case7SourceBlock92RowsPart4Item0 : case7RowOk ((92,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock92RowsPart4Item0_batch).1)
theorem case7SourceBlock92KeysPart4Item0 : decide (((92,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock92RowsPart4Item1 : case7RowOk ((92,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((92,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock92RowsPart4Item0_batch).2)
theorem case7SourceBlock92KeysPart4Item1 : decide (((92,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((92,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock92RowsPart4 : case7RowsForBlock92Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock92Part4, List.all_cons, List.all_nil, case7SourceBlock92RowsPart4Item0, case7SourceBlock92RowsPart4Item1, Bool.true_and]

theorem case7SourceBlock92KeysPart4 :
    case7RowsForBlock92Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock92KeysPart4Item0 (case7BoolAndTrue case7SourceBlock92KeysPart4Item1 rfl))

theorem case7SourceBlock92Rows :
    case7RangeCheck case7ActualBlockRowsOK 92 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock92.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock92 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock92RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock92RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock92RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock92RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock92RowsPart0 p hp

theorem case7SourceBlock92Keys :
    case7RangeCheck case7ActualBlockKeysOK 92 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock92.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock92 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock92KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock92KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock92KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock92KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock92KeysPart0 p hp


theorem case7SourceBlock93Enum :
    case7RangeCheck case7RowBlockCheck 93 1 = true :=
  case7BoundedRows_check 93 (by decide +kernel)

private theorem case7SourceBlock93RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry226.2))) && (((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry228.2)) && ((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry230.2)))) = true := by decide +kernel

theorem case7SourceBlock93RowsPart0Item0 : case7RowOk ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock93KeysPart0Item0 : decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock93RowsPart0Item1 : case7RowOk ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock93KeysPart0Item1 : decide (((93,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock93RowsPart0Item2 : case7RowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock93KeysPart0Item2 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock93RowsPart0Item3 : case7RowOk ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock93KeysPart0Item3 : decide (((93,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock93RowsPart0 : case7RowsForBlock93Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock93Part0, List.all_cons, List.all_nil, case7SourceBlock93RowsPart0Item0, case7SourceBlock93RowsPart0Item1, case7SourceBlock93RowsPart0Item2, case7SourceBlock93RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock93KeysPart0 :
    case7RowsForBlock93Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock93KeysPart0Item0 (case7BoolAndTrue case7SourceBlock93KeysPart0Item1 (case7BoolAndTrue case7SourceBlock93KeysPart0Item2 (case7BoolAndTrue case7SourceBlock93KeysPart0Item3 rfl))))

theorem case7SourceBlock93RowsPart1Item0 : case7RowOk ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock93KeysPart1Item0 : decide (((93,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock93RowsPart1Item1 : case7RowOk ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock93KeysPart1Item1 : decide (((93,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock93RowsPart1Item2 : case7RowOk ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock93KeysPart1Item2 : decide (((93,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock93RowsPart1Item3 : case7RowOk ((93,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock93KeysPart1Item3 : decide (((93,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock93RowsPart1 : case7RowsForBlock93Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock93Part1, List.all_cons, List.all_nil, case7SourceBlock93RowsPart1Item0, case7SourceBlock93RowsPart1Item1, case7SourceBlock93RowsPart1Item2, case7SourceBlock93RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock93KeysPart1 :
    case7RowsForBlock93Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock93KeysPart1Item0 (case7BoolAndTrue case7SourceBlock93KeysPart1Item1 (case7BoolAndTrue case7SourceBlock93KeysPart1Item2 (case7BoolAndTrue case7SourceBlock93KeysPart1Item3 rfl))))

private theorem case7SourceBlock93RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry234.2))) && (((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry236.2)) && ((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry238.2)))) = true := by decide +kernel

theorem case7SourceBlock93RowsPart2Item0 : case7RowOk ((93,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock93KeysPart2Item0 : decide (((93,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock93RowsPart2Item1 : case7RowOk ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock93KeysPart2Item1 : decide (((93,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock93RowsPart2Item2 : case7RowOk ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock93KeysPart2Item2 : decide (((93,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock93RowsPart2Item3 : case7RowOk ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock93KeysPart2Item3 : decide (((93,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock93RowsPart2 : case7RowsForBlock93Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock93Part2, List.all_cons, List.all_nil, case7SourceBlock93RowsPart2Item0, case7SourceBlock93RowsPart2Item1, case7SourceBlock93RowsPart2Item2, case7SourceBlock93RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock93KeysPart2 :
    case7RowsForBlock93Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock93KeysPart2Item0 (case7BoolAndTrue case7SourceBlock93KeysPart2Item1 (case7BoolAndTrue case7SourceBlock93KeysPart2Item2 (case7BoolAndTrue case7SourceBlock93KeysPart2Item3 rfl))))

theorem case7SourceBlock93RowsPart3Item0 : case7RowOk ((93,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock93KeysPart3Item0 : decide (((93,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock93RowsPart3Item1 : case7RowOk ((93,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock93KeysPart3Item1 : decide (((93,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock93RowsPart3Item2 : case7RowOk ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock93KeysPart3Item2 : decide (((93,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock93RowsPart3Item3 : case7RowOk ((93,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock93KeysPart3Item3 : decide (((93,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock93RowsPart3 : case7RowsForBlock93Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock93Part3, List.all_cons, List.all_nil, case7SourceBlock93RowsPart3Item0, case7SourceBlock93RowsPart3Item1, case7SourceBlock93RowsPart3Item2, case7SourceBlock93RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock93KeysPart3 :
    case7RowsForBlock93Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock93KeysPart3Item0 (case7BoolAndTrue case7SourceBlock93KeysPart3Item1 (case7BoolAndTrue case7SourceBlock93KeysPart3Item2 (case7BoolAndTrue case7SourceBlock93KeysPart3Item3 rfl))))

private theorem case7SourceBlock93RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry240.2)) && ((sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 93) case7BEntry253.2))) = true := by decide +kernel

theorem case7SourceBlock93RowsPart4Item0 : case7RowOk ((93,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart4Item0_batch).1).1)
theorem case7SourceBlock93KeysPart4Item0 : decide (((93,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock93RowsPart4Item1 : case7RowOk ((93,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart4Item0_batch).1).2)
theorem case7SourceBlock93KeysPart4Item1 : decide (((93,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock93RowsPart4Item2 : case7RowOk ((93,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart4Item0_batch).2).1)
theorem case7SourceBlock93KeysPart4Item2 : decide (((93,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock93RowsPart4Item3 : case7RowOk ((93,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((93,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock93RowsPart4Item0_batch).2).2)
theorem case7SourceBlock93KeysPart4Item3 : decide (((93,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((93,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock93RowsPart4 : case7RowsForBlock93Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock93Part4, List.all_cons, List.all_nil, case7SourceBlock93RowsPart4Item0, case7SourceBlock93RowsPart4Item1, case7SourceBlock93RowsPart4Item2, case7SourceBlock93RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock93KeysPart4 :
    case7RowsForBlock93Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((93,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock93KeysPart4Item0 (case7BoolAndTrue case7SourceBlock93KeysPart4Item1 (case7BoolAndTrue case7SourceBlock93KeysPart4Item2 (case7BoolAndTrue case7SourceBlock93KeysPart4Item3 rfl))))

theorem case7SourceBlock93Rows :
    case7RangeCheck case7ActualBlockRowsOK 93 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock93.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock93 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock93RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock93RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock93RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock93RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock93RowsPart0 p hp

theorem case7SourceBlock93Keys :
    case7RangeCheck case7ActualBlockKeysOK 93 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock93.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock93 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock93KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock93KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock93KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock93KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock93KeysPart0 p hp


theorem case7SourceBlock94Enum :
    case7RangeCheck case7RowBlockCheck 94 1 = true :=
  case7BoundedRows_check 94 (by decide +kernel)

private theorem case7SourceBlock94RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry242.2)))) = true := by decide +kernel

theorem case7SourceBlock94RowsPart0Item0 : case7RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock94KeysPart0Item0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock94RowsPart0Item1 : case7RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock94KeysPart0Item1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock94RowsPart0Item2 : case7RowOk ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock94KeysPart0Item2 : decide (((94,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock94RowsPart0Item3 : case7RowOk ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock94KeysPart0Item3 : decide (((94,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock94RowsPart0 : case7RowsForBlock94Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock94Part0, List.all_cons, List.all_nil, case7SourceBlock94RowsPart0Item0, case7SourceBlock94RowsPart0Item1, case7SourceBlock94RowsPart0Item2, case7SourceBlock94RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock94KeysPart0 :
    case7RowsForBlock94Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock94KeysPart0Item0 (case7BoolAndTrue case7SourceBlock94KeysPart0Item1 (case7BoolAndTrue case7SourceBlock94KeysPart0Item2 (case7BoolAndTrue case7SourceBlock94KeysPart0Item3 rfl))))

theorem case7SourceBlock94RowsPart1Item0 : case7RowOk ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock94KeysPart1Item0 : decide (((94,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock94RowsPart1Item1 : case7RowOk ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock94KeysPart1Item1 : decide (((94,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock94RowsPart1Item2 : case7RowOk ((94,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock94KeysPart1Item2 : decide (((94,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock94RowsPart1Item3 : case7RowOk ((94,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock94KeysPart1Item3 : decide (((94,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock94RowsPart1 : case7RowsForBlock94Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock94Part1, List.all_cons, List.all_nil, case7SourceBlock94RowsPart1Item0, case7SourceBlock94RowsPart1Item1, case7SourceBlock94RowsPart1Item2, case7SourceBlock94RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock94KeysPart1 :
    case7RowsForBlock94Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock94KeysPart1Item0 (case7BoolAndTrue case7SourceBlock94KeysPart1Item1 (case7BoolAndTrue case7SourceBlock94KeysPart1Item2 (case7BoolAndTrue case7SourceBlock94KeysPart1Item3 rfl))))

private theorem case7SourceBlock94RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry233.2)) && ((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry235.2))) && (((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry243.2)) && ((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry238.2)))) = true := by decide +kernel

theorem case7SourceBlock94RowsPart2Item0 : case7RowOk ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock94KeysPart2Item0 : decide (((94,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock94RowsPart2Item1 : case7RowOk ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock94KeysPart2Item1 : decide (((94,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock94RowsPart2Item2 : case7RowOk ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock94KeysPart2Item2 : decide (((94,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock94RowsPart2Item3 : case7RowOk ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock94KeysPart2Item3 : decide (((94,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock94RowsPart2 : case7RowsForBlock94Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock94Part2, List.all_cons, List.all_nil, case7SourceBlock94RowsPart2Item0, case7SourceBlock94RowsPart2Item1, case7SourceBlock94RowsPart2Item2, case7SourceBlock94RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock94KeysPart2 :
    case7RowsForBlock94Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock94KeysPart2Item0 (case7BoolAndTrue case7SourceBlock94KeysPart2Item1 (case7BoolAndTrue case7SourceBlock94KeysPart2Item2 (case7BoolAndTrue case7SourceBlock94KeysPart2Item3 rfl))))

theorem case7SourceBlock94RowsPart3Item0 : case7RowOk ((94,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock94KeysPart3Item0 : decide (((94,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock94RowsPart3Item1 : case7RowOk ((94,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock94KeysPart3Item1 : decide (((94,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock94RowsPart3Item2 : case7RowOk ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock94KeysPart3Item2 : decide (((94,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock94RowsPart3Item3 : case7RowOk ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock94KeysPart3Item3 : decide (((94,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock94RowsPart3 : case7RowsForBlock94Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock94Part3, List.all_cons, List.all_nil, case7SourceBlock94RowsPart3Item0, case7SourceBlock94RowsPart3Item1, case7SourceBlock94RowsPart3Item2, case7SourceBlock94RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock94KeysPart3 :
    case7RowsForBlock94Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock94KeysPart3Item0 (case7BoolAndTrue case7SourceBlock94KeysPart3Item1 (case7BoolAndTrue case7SourceBlock94KeysPart3Item2 (case7BoolAndTrue case7SourceBlock94KeysPart3Item3 rfl))))

private theorem case7SourceBlock94RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry244.2)) && ((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry245.2))) && (((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry253.2)) && ((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry263.2)))) = true := by decide +kernel

theorem case7SourceBlock94RowsPart4Item0 : case7RowOk ((94,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock94KeysPart4Item0 : decide (((94,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock94RowsPart4Item1 : case7RowOk ((94,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock94KeysPart4Item1 : decide (((94,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock94RowsPart4Item2 : case7RowOk ((94,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock94KeysPart4Item2 : decide (((94,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock94RowsPart4Item3 : case7RowOk ((94,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock94KeysPart4Item3 : decide (((94,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock94RowsPart4 : case7RowsForBlock94Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock94Part4, List.all_cons, List.all_nil, case7SourceBlock94RowsPart4Item0, case7SourceBlock94RowsPart4Item1, case7SourceBlock94RowsPart4Item2, case7SourceBlock94RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock94KeysPart4 :
    case7RowsForBlock94Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock94KeysPart4Item0 (case7BoolAndTrue case7SourceBlock94KeysPart4Item1 (case7BoolAndTrue case7SourceBlock94KeysPart4Item2 (case7BoolAndTrue case7SourceBlock94KeysPart4Item3 rfl))))

theorem case7SourceBlock94RowsPart5Item0 : case7RowOk ((94,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock94KeysPart5Item0 : decide (((94,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock94RowsPart5Item1 : case7RowOk ((94,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock94KeysPart5Item1 : decide (((94,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock94RowsPart5Item2 : case7RowOk ((94,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock94KeysPart5Item2 : decide (((94,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock94RowsPart5Item3 : case7RowOk ((94,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock94RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock94KeysPart5Item3 : decide (((94,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock94RowsPart5 : case7RowsForBlock94Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock94Part5, List.all_cons, List.all_nil, case7SourceBlock94RowsPart5Item0, case7SourceBlock94RowsPart5Item1, case7SourceBlock94RowsPart5Item2, case7SourceBlock94RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock94KeysPart5 :
    case7RowsForBlock94Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock94KeysPart5Item0 (case7BoolAndTrue case7SourceBlock94KeysPart5Item1 (case7BoolAndTrue case7SourceBlock94KeysPart5Item2 (case7BoolAndTrue case7SourceBlock94KeysPart5Item3 rfl))))

private theorem case7SourceBlock94RowsPart6Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry255.2) && (sparseRow (case7LookupBlock case7BlockCache 94) case7BEntry265.2)) = true := by decide +kernel

theorem case7SourceBlock94RowsPart6Item0 : case7RowOk ((94,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock94RowsPart6Item0_batch).1)
theorem case7SourceBlock94KeysPart6Item0 : decide (((94,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock94RowsPart6Item1 : case7RowOk ((94,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((94,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock94RowsPart6Item0_batch).2)
theorem case7SourceBlock94KeysPart6Item1 : decide (((94,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((94,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock94RowsPart6 : case7RowsForBlock94Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock94Part6, List.all_cons, List.all_nil, case7SourceBlock94RowsPart6Item0, case7SourceBlock94RowsPart6Item1, Bool.true_and]

theorem case7SourceBlock94KeysPart6 :
    case7RowsForBlock94Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((94,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock94KeysPart6Item0 (case7BoolAndTrue case7SourceBlock94KeysPart6Item1 rfl))

theorem case7SourceBlock94Rows :
    case7RangeCheck case7ActualBlockRowsOK 94 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock94.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock94 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock94RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock94RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock94RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock94RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock94RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock94RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock94RowsPart0 p hp

theorem case7SourceBlock94Keys :
    case7RangeCheck case7ActualBlockKeysOK 94 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock94.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock94 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock94KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock94KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock94KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock94KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock94KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock94KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock94KeysPart0 p hp


theorem case7SourceBlock95Enum :
    case7RangeCheck case7RowBlockCheck 95 1 = true :=
  case7BoundedRows_check 95 (by decide +kernel)

private theorem case7SourceBlock95RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry242.2)))) = true := by decide +kernel

theorem case7SourceBlock95RowsPart0Item0 : case7RowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock95KeysPart0Item0 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock95RowsPart0Item1 : case7RowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock95KeysPart0Item1 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock95RowsPart0Item2 : case7RowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock95KeysPart0Item2 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock95RowsPart0Item3 : case7RowOk ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock95KeysPart0Item3 : decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock95RowsPart0 : case7RowsForBlock95Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part0, List.all_cons, List.all_nil, case7SourceBlock95RowsPart0Item0, case7SourceBlock95RowsPart0Item1, case7SourceBlock95RowsPart0Item2, case7SourceBlock95RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart0 :
    case7RowsForBlock95Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart0Item0 (case7BoolAndTrue case7SourceBlock95KeysPart0Item1 (case7BoolAndTrue case7SourceBlock95KeysPart0Item2 (case7BoolAndTrue case7SourceBlock95KeysPart0Item3 rfl))))

theorem case7SourceBlock95RowsPart1Item0 : case7RowOk ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock95KeysPart1Item0 : decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock95RowsPart1Item1 : case7RowOk ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock95KeysPart1Item1 : decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock95RowsPart1Item2 : case7RowOk ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock95KeysPart1Item2 : decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock95RowsPart1Item3 : case7RowOk ((95,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock95KeysPart1Item3 : decide (((95,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock95RowsPart1 : case7RowsForBlock95Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part1, List.all_cons, List.all_nil, case7SourceBlock95RowsPart1Item0, case7SourceBlock95RowsPart1Item1, case7SourceBlock95RowsPart1Item2, case7SourceBlock95RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart1 :
    case7RowsForBlock95Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart1Item0 (case7BoolAndTrue case7SourceBlock95KeysPart1Item1 (case7BoolAndTrue case7SourceBlock95KeysPart1Item2 (case7BoolAndTrue case7SourceBlock95KeysPart1Item3 rfl))))

private theorem case7SourceBlock95RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry248.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry234.2))) && (((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry236.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry243.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry249.2)))) = true := by decide +kernel

theorem case7SourceBlock95RowsPart2Item0 : case7RowOk ((95,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock95KeysPart2Item0 : decide (((95,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248 (by decide))

theorem case7SourceBlock95RowsPart2Item1 : case7RowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock95KeysPart2Item1 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock95RowsPart2Item2 : case7RowOk ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock95KeysPart2Item2 : decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock95RowsPart2Item3 : case7RowOk ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock95KeysPart2Item3 : decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock95RowsPart2 : case7RowsForBlock95Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part2, List.all_cons, List.all_nil, case7SourceBlock95RowsPart2Item0, case7SourceBlock95RowsPart2Item1, case7SourceBlock95RowsPart2Item2, case7SourceBlock95RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart2 :
    case7RowsForBlock95Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart2Item0 (case7BoolAndTrue case7SourceBlock95KeysPart2Item1 (case7BoolAndTrue case7SourceBlock95KeysPart2Item2 (case7BoolAndTrue case7SourceBlock95KeysPart2Item3 rfl))))

theorem case7SourceBlock95RowsPart3Item0 : case7RowOk ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock95KeysPart3Item0 : decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock95RowsPart3Item1 : case7RowOk ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock95KeysPart3Item1 : decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock95RowsPart3Item2 : case7RowOk ((95,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock95KeysPart3Item2 : decide (((95,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock95RowsPart3Item3 : case7RowOk ((95,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock95KeysPart3Item3 : decide (((95,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249 (by decide))

theorem case7SourceBlock95RowsPart3 : case7RowsForBlock95Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part3, List.all_cons, List.all_nil, case7SourceBlock95RowsPart3Item0, case7SourceBlock95RowsPart3Item1, case7SourceBlock95RowsPart3Item2, case7SourceBlock95RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart3 :
    case7RowsForBlock95Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart3Item0 (case7BoolAndTrue case7SourceBlock95KeysPart3Item1 (case7BoolAndTrue case7SourceBlock95KeysPart3Item2 (case7BoolAndTrue case7SourceBlock95KeysPart3Item3 rfl))))

private theorem case7SourceBlock95RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry238.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry244.2))) && (((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry250.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry240.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry245.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry251.2)))) = true := by decide +kernel

theorem case7SourceBlock95RowsPart4Item0 : case7RowOk ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock95KeysPart4Item0 : decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock95RowsPart4Item1 : case7RowOk ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock95KeysPart4Item1 : decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock95RowsPart4Item2 : case7RowOk ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock95KeysPart4Item2 : decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock95RowsPart4Item3 : case7RowOk ((95,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock95KeysPart4Item3 : decide (((95,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock95RowsPart4 : case7RowsForBlock95Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part4, List.all_cons, List.all_nil, case7SourceBlock95RowsPart4Item0, case7SourceBlock95RowsPart4Item1, case7SourceBlock95RowsPart4Item2, case7SourceBlock95RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart4 :
    case7RowsForBlock95Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart4Item0 (case7BoolAndTrue case7SourceBlock95KeysPart4Item1 (case7BoolAndTrue case7SourceBlock95KeysPart4Item2 (case7BoolAndTrue case7SourceBlock95KeysPart4Item3 rfl))))

theorem case7SourceBlock95RowsPart5Item0 : case7RowOk ((95,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock95KeysPart5Item0 : decide (((95,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250 (by decide))

theorem case7SourceBlock95RowsPart5Item1 : case7RowOk ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock95KeysPart5Item1 : decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock95RowsPart5Item2 : case7RowOk ((95,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock95KeysPart5Item2 : decide (((95,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock95RowsPart5Item3 : case7RowOk ((95,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock95KeysPart5Item3 : decide (((95,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251 (by decide))

theorem case7SourceBlock95RowsPart5 : case7RowsForBlock95Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part5, List.all_cons, List.all_nil, case7SourceBlock95RowsPart5Item0, case7SourceBlock95RowsPart5Item1, case7SourceBlock95RowsPart5Item2, case7SourceBlock95RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart5 :
    case7RowsForBlock95Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart5Item0 (case7BoolAndTrue case7SourceBlock95KeysPart5Item1 (case7BoolAndTrue case7SourceBlock95KeysPart5Item2 (case7BoolAndTrue case7SourceBlock95KeysPart5Item3 rfl))))

private theorem case7SourceBlock95RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry252.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry246.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry253.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry254.2))) && (((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry263.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry264.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry276.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry255.2)))) = true := by decide +kernel

theorem case7SourceBlock95RowsPart6Item0 : case7RowOk ((95,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock95KeysPart6Item0 : decide (((95,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252 (by decide))

theorem case7SourceBlock95RowsPart6Item1 : case7RowOk ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock95KeysPart6Item1 : decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock95RowsPart6Item2 : case7RowOk ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock95KeysPart6Item2 : decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock95RowsPart6Item3 : case7RowOk ((95,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock95KeysPart6Item3 : decide (((95,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock95RowsPart6 : case7RowsForBlock95Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part6, List.all_cons, List.all_nil, case7SourceBlock95RowsPart6Item0, case7SourceBlock95RowsPart6Item1, case7SourceBlock95RowsPart6Item2, case7SourceBlock95RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart6 :
    case7RowsForBlock95Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart6Item0 (case7BoolAndTrue case7SourceBlock95KeysPart6Item1 (case7BoolAndTrue case7SourceBlock95KeysPart6Item2 (case7BoolAndTrue case7SourceBlock95KeysPart6Item3 rfl))))

theorem case7SourceBlock95RowsPart7Item0 : case7RowOk ((95,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock95KeysPart7Item0 : decide (((95,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock95RowsPart7Item1 : case7RowOk ((95,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock95KeysPart7Item1 : decide (((95,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264 (by decide))

theorem case7SourceBlock95RowsPart7Item2 : case7RowOk ((95,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry276 case7BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock95KeysPart7Item2 : decide (((95,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry276 case7BEntryMem276 (by decide))

theorem case7SourceBlock95RowsPart7Item3 : case7RowOk ((95,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock95KeysPart7Item3 : decide (((95,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock95RowsPart7 : case7RowsForBlock95Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part7, List.all_cons, List.all_nil, case7SourceBlock95RowsPart7Item0, case7SourceBlock95RowsPart7Item1, case7SourceBlock95RowsPart7Item2, case7SourceBlock95RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart7 :
    case7RowsForBlock95Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart7Item0 (case7BoolAndTrue case7SourceBlock95KeysPart7Item1 (case7BoolAndTrue case7SourceBlock95KeysPart7Item2 (case7BoolAndTrue case7SourceBlock95KeysPart7Item3 rfl))))

private theorem case7SourceBlock95RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry265.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry266.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry278.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry267.2))) && (((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry280.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry283.2)) && ((sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry284.2) && (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry285.2)))) = true := by decide +kernel

theorem case7SourceBlock95RowsPart8Item0 : case7RowOk ((95,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock95KeysPart8Item0 : decide (((95,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock95RowsPart8Item1 : case7RowOk ((95,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock95KeysPart8Item1 : decide (((95,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266 (by decide))

theorem case7SourceBlock95RowsPart8Item2 : case7RowOk ((95,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry278 case7BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock95KeysPart8Item2 : decide (((95,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry278 case7BEntryMem278 (by decide))

theorem case7SourceBlock95RowsPart8Item3 : case7RowOk ((95,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock95KeysPart8Item3 : decide (((95,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267 (by decide))

theorem case7SourceBlock95RowsPart8 : case7RowsForBlock95Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part8, List.all_cons, List.all_nil, case7SourceBlock95RowsPart8Item0, case7SourceBlock95RowsPart8Item1, case7SourceBlock95RowsPart8Item2, case7SourceBlock95RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart8 :
    case7RowsForBlock95Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart8Item0 (case7BoolAndTrue case7SourceBlock95KeysPart8Item1 (case7BoolAndTrue case7SourceBlock95KeysPart8Item2 (case7BoolAndTrue case7SourceBlock95KeysPart8Item3 rfl))))

theorem case7SourceBlock95RowsPart9Item0 : case7RowOk ((95,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry280 case7BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock95KeysPart9Item0 : decide (((95,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry280 case7BEntryMem280 (by decide))

theorem case7SourceBlock95RowsPart9Item1 : case7RowOk ((95,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock95KeysPart9Item1 : decide (((95,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry283 case7BEntryMem283 (by decide))

theorem case7SourceBlock95RowsPart9Item2 : case7RowOk ((95,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock95KeysPart9Item2 : decide (((95,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry284 case7BEntryMem284 (by decide))

theorem case7SourceBlock95RowsPart9Item3 : case7RowOk ((95,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry285 case7BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock95RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock95KeysPart9Item3 : decide (((95,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry285 case7BEntryMem285 (by decide))

theorem case7SourceBlock95RowsPart9 : case7RowsForBlock95Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part9, List.all_cons, List.all_nil, case7SourceBlock95RowsPart9Item0, case7SourceBlock95RowsPart9Item1, case7SourceBlock95RowsPart9Item2, case7SourceBlock95RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock95KeysPart9 :
    case7RowsForBlock95Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((95,⟨3,1,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart9Item0 (case7BoolAndTrue case7SourceBlock95KeysPart9Item1 (case7BoolAndTrue case7SourceBlock95KeysPart9Item2 (case7BoolAndTrue case7SourceBlock95KeysPart9Item3 rfl))))

private theorem case7SourceBlock95RowsPart10Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 95) case7BEntry286.2) = true := by decide +kernel

theorem case7SourceBlock95RowsPart10Item0 : case7RowOk ((95,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((95,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry286 case7BEntryMem286
    (by decide) (sparseRow_zero case7SourceBlock95RowsPart10Item0_batch)
theorem case7SourceBlock95KeysPart10Item0 : decide (((95,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((95,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry286 case7BEntryMem286 (by decide))

theorem case7SourceBlock95RowsPart10 : case7RowsForBlock95Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock95Part10, List.all_cons, List.all_nil, case7SourceBlock95RowsPart10Item0, Bool.true_and]

theorem case7SourceBlock95KeysPart10 :
    case7RowsForBlock95Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock95KeysPart10Item0 rfl)

theorem case7SourceBlock95Rows :
    case7RangeCheck case7ActualBlockRowsOK 95 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock95.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock95 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock95RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock95RowsPart0 p hp

theorem case7SourceBlock95Keys :
    case7RangeCheck case7ActualBlockKeysOK 95 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock95.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock95 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock95KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock95KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
