module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock80Enum :
    case7RangeCheck case7RowBlockCheck 80 1 = true :=
  case7BoundedRows_check 80 (by decide +kernel)

private theorem case7SourceBlock80RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry172.2)))) = true := by decide +kernel

theorem case7SourceBlock80RowsPart0Item0 : case7RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock80KeysPart0Item0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock80RowsPart0Item1 : case7RowOk ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock80KeysPart0Item1 : decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock80RowsPart0Item2 : case7RowOk ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock80KeysPart0Item2 : decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock80RowsPart0Item3 : case7RowOk ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock80KeysPart0Item3 : decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock80RowsPart0 : case7RowsForBlock80Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part0, List.all_cons, List.all_nil, case7SourceBlock80RowsPart0Item0, case7SourceBlock80RowsPart0Item1, case7SourceBlock80RowsPart0Item2, case7SourceBlock80RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart0 :
    case7RowsForBlock80Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart0Item0 (case7BoolAndTrue case7SourceBlock80KeysPart0Item1 (case7BoolAndTrue case7SourceBlock80KeysPart0Item2 (case7BoolAndTrue case7SourceBlock80KeysPart0Item3 rfl))))

theorem case7SourceBlock80RowsPart1Item0 : case7RowOk ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock80KeysPart1Item0 : decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock80RowsPart1Item1 : case7RowOk ((80,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock80KeysPart1Item1 : decide (((80,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock80RowsPart1Item2 : case7RowOk ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock80KeysPart1Item2 : decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock80RowsPart1Item3 : case7RowOk ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock80KeysPart1Item3 : decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock80RowsPart1 : case7RowsForBlock80Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part1, List.all_cons, List.all_nil, case7SourceBlock80RowsPart1Item0, case7SourceBlock80RowsPart1Item1, case7SourceBlock80RowsPart1Item2, case7SourceBlock80RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart1 :
    case7RowsForBlock80Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart1Item0 (case7BoolAndTrue case7SourceBlock80KeysPart1Item1 (case7BoolAndTrue case7SourceBlock80KeysPart1Item2 (case7BoolAndTrue case7SourceBlock80KeysPart1Item3 rfl))))

private theorem case7SourceBlock80RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry173.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry174.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry181.2))) && (((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry228.2)))) = true := by decide +kernel

theorem case7SourceBlock80RowsPart2Item0 : case7RowOk ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock80KeysPart2Item0 : decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock80RowsPart2Item1 : case7RowOk ((80,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock80KeysPart2Item1 : decide (((80,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock80RowsPart2Item2 : case7RowOk ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock80KeysPart2Item2 : decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock80RowsPart2Item3 : case7RowOk ((80,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock80KeysPart2Item3 : decide (((80,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock80RowsPart2 : case7RowsForBlock80Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part2, List.all_cons, List.all_nil, case7SourceBlock80RowsPart2Item0, case7SourceBlock80RowsPart2Item1, case7SourceBlock80RowsPart2Item2, case7SourceBlock80RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart2 :
    case7RowsForBlock80Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart2Item0 (case7BoolAndTrue case7SourceBlock80KeysPart2Item1 (case7BoolAndTrue case7SourceBlock80KeysPart2Item2 (case7BoolAndTrue case7SourceBlock80KeysPart2Item3 rfl))))

theorem case7SourceBlock80RowsPart3Item0 : case7RowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock80KeysPart3Item0 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock80RowsPart3Item1 : case7RowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock80KeysPart3Item1 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock80RowsPart3Item2 : case7RowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock80KeysPart3Item2 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock80RowsPart3Item3 : case7RowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock80KeysPart3Item3 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock80RowsPart3 : case7RowsForBlock80Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part3, List.all_cons, List.all_nil, case7SourceBlock80RowsPart3Item0, case7SourceBlock80RowsPart3Item1, case7SourceBlock80RowsPart3Item2, case7SourceBlock80RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart3 :
    case7RowsForBlock80Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart3Item0 (case7BoolAndTrue case7SourceBlock80KeysPart3Item1 (case7BoolAndTrue case7SourceBlock80KeysPart3Item2 (case7BoolAndTrue case7SourceBlock80KeysPart3Item3 rfl))))

private theorem case7SourceBlock80RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry242.2))) && (((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry233.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry235.2)))) = true := by decide +kernel

theorem case7SourceBlock80RowsPart4Item0 : case7RowOk ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock80KeysPart4Item0 : decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock80RowsPart4Item1 : case7RowOk ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock80KeysPart4Item1 : decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock80RowsPart4Item2 : case7RowOk ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock80KeysPart4Item2 : decide (((80,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock80RowsPart4Item3 : case7RowOk ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock80KeysPart4Item3 : decide (((80,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock80RowsPart4 : case7RowsForBlock80Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part4, List.all_cons, List.all_nil, case7SourceBlock80RowsPart4Item0, case7SourceBlock80RowsPart4Item1, case7SourceBlock80RowsPart4Item2, case7SourceBlock80RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart4 :
    case7RowsForBlock80Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart4Item0 (case7BoolAndTrue case7SourceBlock80KeysPart4Item1 (case7BoolAndTrue case7SourceBlock80KeysPart4Item2 (case7BoolAndTrue case7SourceBlock80KeysPart4Item3 rfl))))

theorem case7SourceBlock80RowsPart5Item0 : case7RowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock80KeysPart5Item0 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock80RowsPart5Item1 : case7RowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock80KeysPart5Item1 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock80RowsPart5Item2 : case7RowOk ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock80KeysPart5Item2 : decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock80RowsPart5Item3 : case7RowOk ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock80KeysPart5Item3 : decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock80RowsPart5 : case7RowsForBlock80Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part5, List.all_cons, List.all_nil, case7SourceBlock80RowsPart5Item0, case7SourceBlock80RowsPart5Item1, case7SourceBlock80RowsPart5Item2, case7SourceBlock80RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart5 :
    case7RowsForBlock80Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart5Item0 (case7BoolAndTrue case7SourceBlock80KeysPart5Item1 (case7BoolAndTrue case7SourceBlock80KeysPart5Item2 (case7BoolAndTrue case7SourceBlock80KeysPart5Item3 rfl))))

private theorem case7SourceBlock80RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry243.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry238.2))) && (((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry244.2)) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry245.2)))) = true := by decide +kernel

theorem case7SourceBlock80RowsPart6Item0 : case7RowOk ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock80KeysPart6Item0 : decide (((80,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock80RowsPart6Item1 : case7RowOk ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock80KeysPart6Item1 : decide (((80,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock80RowsPart6Item2 : case7RowOk ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock80KeysPart6Item2 : decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock80RowsPart6Item3 : case7RowOk ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock80KeysPart6Item3 : decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock80RowsPart6 : case7RowsForBlock80Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part6, List.all_cons, List.all_nil, case7SourceBlock80RowsPart6Item0, case7SourceBlock80RowsPart6Item1, case7SourceBlock80RowsPart6Item2, case7SourceBlock80RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart6 :
    case7RowsForBlock80Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart6Item0 (case7BoolAndTrue case7SourceBlock80KeysPart6Item1 (case7BoolAndTrue case7SourceBlock80KeysPart6Item2 (case7BoolAndTrue case7SourceBlock80KeysPart6Item3 rfl))))

theorem case7SourceBlock80RowsPart7Item0 : case7RowOk ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock80KeysPart7Item0 : decide (((80,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock80RowsPart7Item1 : case7RowOk ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock80KeysPart7Item1 : decide (((80,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock80RowsPart7Item2 : case7RowOk ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock80KeysPart7Item2 : decide (((80,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock80RowsPart7Item3 : case7RowOk ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock80KeysPart7Item3 : decide (((80,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock80RowsPart7 : case7RowsForBlock80Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part7, List.all_cons, List.all_nil, case7SourceBlock80RowsPart7Item0, case7SourceBlock80RowsPart7Item1, case7SourceBlock80RowsPart7Item2, case7SourceBlock80RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock80KeysPart7 :
    case7RowsForBlock80Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart7Item0 (case7BoolAndTrue case7SourceBlock80KeysPart7Item1 (case7BoolAndTrue case7SourceBlock80KeysPart7Item2 (case7BoolAndTrue case7SourceBlock80KeysPart7Item3 rfl))))

private theorem case7SourceBlock80RowsPart8Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry246.2) && ((sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry253.2) && (sparseRow (case7LookupBlock case7BlockCache 80) case7BEntry241.2))) = true := by decide +kernel

theorem case7SourceBlock80RowsPart8Item0 : case7RowOk ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock80RowsPart8Item0_batch).1)
theorem case7SourceBlock80KeysPart8Item0 : decide (((80,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock80RowsPart8Item1 : case7RowOk ((80,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart8Item0_batch).2).1)
theorem case7SourceBlock80KeysPart8Item1 : decide (((80,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock80RowsPart8Item2 : case7RowOk ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock80RowsPart8Item0_batch).2).2)
theorem case7SourceBlock80KeysPart8Item2 : decide (((80,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock80RowsPart8 : case7RowsForBlock80Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock80Part8, List.all_cons, List.all_nil, case7SourceBlock80RowsPart8Item0, case7SourceBlock80RowsPart8Item1, case7SourceBlock80RowsPart8Item2, Bool.true_and]

theorem case7SourceBlock80KeysPart8 :
    case7RowsForBlock80Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((80,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock80KeysPart8Item0 (case7BoolAndTrue case7SourceBlock80KeysPart8Item1 (case7BoolAndTrue case7SourceBlock80KeysPart8Item2 rfl)))

theorem case7SourceBlock80Rows :
    case7RangeCheck case7ActualBlockRowsOK 80 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock80.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock80RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock80RowsPart0 p hp

theorem case7SourceBlock80Keys :
    case7RangeCheck case7ActualBlockKeysOK 80 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock80.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock80KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock80KeysPart0 p hp


theorem case7SourceBlock81Enum :
    case7RangeCheck case7RowBlockCheck 81 1 = true :=
  case7BoundedRows_check 81 (by decide +kernel)

private theorem case7SourceBlock81RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry172.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry226.2)))) = true := by decide +kernel

theorem case7SourceBlock81RowsPart0Item0 : case7RowOk ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock81KeysPart0Item0 : decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock81RowsPart0Item1 : case7RowOk ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock81KeysPart0Item1 : decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock81RowsPart0Item2 : case7RowOk ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock81KeysPart0Item2 : decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock81RowsPart0Item3 : case7RowOk ((81,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock81KeysPart0Item3 : decide (((81,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock81RowsPart0 : case7RowsForBlock81Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part0, List.all_cons, List.all_nil, case7SourceBlock81RowsPart0Item0, case7SourceBlock81RowsPart0Item1, case7SourceBlock81RowsPart0Item2, case7SourceBlock81RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart0 :
    case7RowsForBlock81Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart0Item0 (case7BoolAndTrue case7SourceBlock81KeysPart0Item1 (case7BoolAndTrue case7SourceBlock81KeysPart0Item2 (case7BoolAndTrue case7SourceBlock81KeysPart0Item3 rfl))))

theorem case7SourceBlock81RowsPart1Item0 : case7RowOk ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock81KeysPart1Item0 : decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock81RowsPart1Item1 : case7RowOk ((81,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock81KeysPart1Item1 : decide (((81,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock81RowsPart1Item2 : case7RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock81KeysPart1Item2 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock81RowsPart1Item3 : case7RowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock81KeysPart1Item3 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock81RowsPart1 : case7RowsForBlock81Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part1, List.all_cons, List.all_nil, case7SourceBlock81RowsPart1Item0, case7SourceBlock81RowsPart1Item1, case7SourceBlock81RowsPart1Item2, case7SourceBlock81RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart1 :
    case7RowsForBlock81Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart1Item0 (case7BoolAndTrue case7SourceBlock81KeysPart1Item1 (case7BoolAndTrue case7SourceBlock81KeysPart1Item2 (case7BoolAndTrue case7SourceBlock81KeysPart1Item3 rfl))))

private theorem case7SourceBlock81RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry228.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry230.2))) && (((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry242.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry248.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock81RowsPart2Item0 : case7RowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock81KeysPart2Item0 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock81RowsPart2Item1 : case7RowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock81KeysPart2Item1 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock81RowsPart2Item2 : case7RowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock81KeysPart2Item2 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock81RowsPart2Item3 : case7RowOk ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock81KeysPart2Item3 : decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock81RowsPart2 : case7RowsForBlock81Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part2, List.all_cons, List.all_nil, case7SourceBlock81RowsPart2Item0, case7SourceBlock81RowsPart2Item1, case7SourceBlock81RowsPart2Item2, case7SourceBlock81RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart2 :
    case7RowsForBlock81Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart2Item0 (case7BoolAndTrue case7SourceBlock81KeysPart2Item1 (case7BoolAndTrue case7SourceBlock81KeysPart2Item2 (case7BoolAndTrue case7SourceBlock81KeysPart2Item3 rfl))))

theorem case7SourceBlock81RowsPart3Item0 : case7RowOk ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock81KeysPart3Item0 : decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock81RowsPart3Item1 : case7RowOk ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock81KeysPart3Item1 : decide (((81,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock81RowsPart3Item2 : case7RowOk ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock81KeysPart3Item2 : decide (((81,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248 (by decide))

theorem case7SourceBlock81RowsPart3Item3 : case7RowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock81KeysPart3Item3 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock81RowsPart3 : case7RowsForBlock81Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part3, List.all_cons, List.all_nil, case7SourceBlock81RowsPart3Item0, case7SourceBlock81RowsPart3Item1, case7SourceBlock81RowsPart3Item2, case7SourceBlock81RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart3 :
    case7RowsForBlock81Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart3Item0 (case7BoolAndTrue case7SourceBlock81KeysPart3Item1 (case7BoolAndTrue case7SourceBlock81KeysPart3Item2 (case7BoolAndTrue case7SourceBlock81KeysPart3Item3 rfl))))

private theorem case7SourceBlock81RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry234.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry236.2))) && (((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry243.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry249.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry238.2)))) = true := by decide +kernel

theorem case7SourceBlock81RowsPart4Item0 : case7RowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock81KeysPart4Item0 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock81RowsPart4Item1 : case7RowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock81KeysPart4Item1 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock81RowsPart4Item2 : case7RowOk ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock81KeysPart4Item2 : decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock81RowsPart4Item3 : case7RowOk ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock81KeysPart4Item3 : decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock81RowsPart4 : case7RowsForBlock81Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part4, List.all_cons, List.all_nil, case7SourceBlock81RowsPart4Item0, case7SourceBlock81RowsPart4Item1, case7SourceBlock81RowsPart4Item2, case7SourceBlock81RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart4 :
    case7RowsForBlock81Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart4Item0 (case7BoolAndTrue case7SourceBlock81KeysPart4Item1 (case7BoolAndTrue case7SourceBlock81KeysPart4Item2 (case7BoolAndTrue case7SourceBlock81KeysPart4Item3 rfl))))

theorem case7SourceBlock81RowsPart5Item0 : case7RowOk ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock81KeysPart5Item0 : decide (((81,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock81RowsPart5Item1 : case7RowOk ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock81KeysPart5Item1 : decide (((81,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249 (by decide))

theorem case7SourceBlock81RowsPart5Item2 : case7RowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock81KeysPart5Item2 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock81RowsPart5Item3 : case7RowOk ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock81KeysPart5Item3 : decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock81RowsPart5 : case7RowsForBlock81Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part5, List.all_cons, List.all_nil, case7SourceBlock81RowsPart5Item0, case7SourceBlock81RowsPart5Item1, case7SourceBlock81RowsPart5Item2, case7SourceBlock81RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart5 :
    case7RowsForBlock81Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart5Item0 (case7BoolAndTrue case7SourceBlock81KeysPart5Item1 (case7BoolAndTrue case7SourceBlock81KeysPart5Item2 (case7BoolAndTrue case7SourceBlock81KeysPart5Item3 rfl))))

private theorem case7SourceBlock81RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry244.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry250.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry240.2))) && (((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry245.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry251.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry252.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry246.2)))) = true := by decide +kernel

theorem case7SourceBlock81RowsPart6Item0 : case7RowOk ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock81KeysPart6Item0 : decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock81RowsPart6Item1 : case7RowOk ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock81KeysPart6Item1 : decide (((81,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock81RowsPart6Item2 : case7RowOk ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock81KeysPart6Item2 : decide (((81,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250 (by decide))

theorem case7SourceBlock81RowsPart6Item3 : case7RowOk ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock81KeysPart6Item3 : decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock81RowsPart6 : case7RowsForBlock81Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part6, List.all_cons, List.all_nil, case7SourceBlock81RowsPart6Item0, case7SourceBlock81RowsPart6Item1, case7SourceBlock81RowsPart6Item2, case7SourceBlock81RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart6 :
    case7RowsForBlock81Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart6Item0 (case7BoolAndTrue case7SourceBlock81KeysPart6Item1 (case7BoolAndTrue case7SourceBlock81KeysPart6Item2 (case7BoolAndTrue case7SourceBlock81KeysPart6Item3 rfl))))

theorem case7SourceBlock81RowsPart7Item0 : case7RowOk ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock81KeysPart7Item0 : decide (((81,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock81RowsPart7Item1 : case7RowOk ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock81KeysPart7Item1 : decide (((81,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251 (by decide))

theorem case7SourceBlock81RowsPart7Item2 : case7RowOk ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock81KeysPart7Item2 : decide (((81,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252 (by decide))

theorem case7SourceBlock81RowsPart7Item3 : case7RowOk ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock81KeysPart7Item3 : decide (((81,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock81RowsPart7 : case7RowsForBlock81Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part7, List.all_cons, List.all_nil, case7SourceBlock81RowsPart7Item0, case7SourceBlock81RowsPart7Item1, case7SourceBlock81RowsPart7Item2, case7SourceBlock81RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart7 :
    case7RowsForBlock81Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart7Item0 (case7BoolAndTrue case7SourceBlock81KeysPart7Item1 (case7BoolAndTrue case7SourceBlock81KeysPart7Item2 (case7BoolAndTrue case7SourceBlock81KeysPart7Item3 rfl))))

private theorem case7SourceBlock81RowsPart8Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry253.2) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry263.2))) && (((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry255.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry265.2)) && ((sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry241.2) && (sparseRow (case7LookupBlock case7BlockCache 81) case7BEntry247.2)))) = true := by decide +kernel

theorem case7SourceBlock81RowsPart8Item0 : case7RowOk ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart8Item0_batch).1).1)
theorem case7SourceBlock81KeysPart8Item0 : decide (((81,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock81RowsPart8Item1 : case7RowOk ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock81KeysPart8Item1 : decide (((81,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock81RowsPart8Item2 : case7RowOk ((81,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock81KeysPart8Item2 : decide (((81,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock81RowsPart8Item3 : case7RowOk ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock81KeysPart8Item3 : decide (((81,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock81RowsPart8 : case7RowsForBlock81Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part8, List.all_cons, List.all_nil, case7SourceBlock81RowsPart8Item0, case7SourceBlock81RowsPart8Item1, case7SourceBlock81RowsPart8Item2, case7SourceBlock81RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock81KeysPart8 :
    case7RowsForBlock81Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart8Item0 (case7BoolAndTrue case7SourceBlock81KeysPart8Item1 (case7BoolAndTrue case7SourceBlock81KeysPart8Item2 (case7BoolAndTrue case7SourceBlock81KeysPart8Item3 rfl))))

theorem case7SourceBlock81RowsPart9Item0 : case7RowOk ((81,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock81KeysPart9Item0 : decide (((81,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock81RowsPart9Item1 : case7RowOk ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock81KeysPart9Item1 : decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock81RowsPart9Item2 : case7RowOk ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock81RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock81KeysPart9Item2 : decide (((81,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247 (by decide))

theorem case7SourceBlock81RowsPart9 : case7RowsForBlock81Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock81Part9, List.all_cons, List.all_nil, case7SourceBlock81RowsPart9Item0, case7SourceBlock81RowsPart9Item1, case7SourceBlock81RowsPart9Item2, Bool.true_and]

theorem case7SourceBlock81KeysPart9 :
    case7RowsForBlock81Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock81KeysPart9Item0 (case7BoolAndTrue case7SourceBlock81KeysPart9Item1 (case7BoolAndTrue case7SourceBlock81KeysPart9Item2 rfl)))

theorem case7SourceBlock81Rows :
    case7RangeCheck case7ActualBlockRowsOK 81 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock81.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock81 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock81RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock81RowsPart0 p hp

theorem case7SourceBlock81Keys :
    case7RangeCheck case7ActualBlockKeysOK 81 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock81.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock81 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock81KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock81KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
