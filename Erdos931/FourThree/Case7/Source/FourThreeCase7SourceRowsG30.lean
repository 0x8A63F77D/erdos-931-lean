module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock96Enum :
    case7RangeCheck case7RowBlockCheck 96 1 = true :=
  case7BoundedRows_check 96 (by decide +kernel)

private theorem case7SourceBlock96RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry171.2)))) = true := by decide +kernel

theorem case7SourceBlock96RowsPart0Item0 : case7RowOk ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock96KeysPart0Item0 : decide (((96,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock96RowsPart0Item1 : case7RowOk ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock96KeysPart0Item1 : decide (((96,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock96RowsPart0Item2 : case7RowOk ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock96KeysPart0Item2 : decide (((96,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock96RowsPart0Item3 : case7RowOk ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock96KeysPart0Item3 : decide (((96,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock96RowsPart0 : case7RowsForBlock96Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock96Part0, List.all_cons, List.all_nil, case7SourceBlock96RowsPart0Item0, case7SourceBlock96RowsPart0Item1, case7SourceBlock96RowsPart0Item2, case7SourceBlock96RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock96KeysPart0 :
    case7RowsForBlock96Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock96KeysPart0Item0 (case7BoolAndTrue case7SourceBlock96KeysPart0Item1 (case7BoolAndTrue case7SourceBlock96KeysPart0Item2 (case7BoolAndTrue case7SourceBlock96KeysPart0Item3 rfl))))

theorem case7SourceBlock96RowsPart1Item0 : case7RowOk ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock96KeysPart1Item0 : decide (((96,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock96RowsPart1Item1 : case7RowOk ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock96KeysPart1Item1 : decide (((96,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock96RowsPart1Item2 : case7RowOk ((96,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock96KeysPart1Item2 : decide (((96,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock96RowsPart1Item3 : case7RowOk ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock96KeysPart1Item3 : decide (((96,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock96RowsPart1 : case7RowsForBlock96Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock96Part1, List.all_cons, List.all_nil, case7SourceBlock96RowsPart1Item0, case7SourceBlock96RowsPart1Item1, case7SourceBlock96RowsPart1Item2, case7SourceBlock96RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock96KeysPart1 :
    case7RowsForBlock96Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock96KeysPart1Item0 (case7BoolAndTrue case7SourceBlock96KeysPart1Item1 (case7BoolAndTrue case7SourceBlock96KeysPart1Item2 (case7BoolAndTrue case7SourceBlock96KeysPart1Item3 rfl))))

private theorem case7SourceBlock96RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry173.2)) && ((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry174.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry175.2))) && (((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry181.2)) && ((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry187.2)))) = true := by decide +kernel

theorem case7SourceBlock96RowsPart2Item0 : case7RowOk ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock96KeysPart2Item0 : decide (((96,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock96RowsPart2Item1 : case7RowOk ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock96KeysPart2Item1 : decide (((96,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock96RowsPart2Item2 : case7RowOk ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock96KeysPart2Item2 : decide (((96,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock96RowsPart2Item3 : case7RowOk ((96,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock96KeysPart2Item3 : decide (((96,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock96RowsPart2 : case7RowsForBlock96Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock96Part2, List.all_cons, List.all_nil, case7SourceBlock96RowsPart2Item0, case7SourceBlock96RowsPart2Item1, case7SourceBlock96RowsPart2Item2, case7SourceBlock96RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock96KeysPart2 :
    case7RowsForBlock96Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock96KeysPart2Item0 (case7BoolAndTrue case7SourceBlock96KeysPart2Item1 (case7BoolAndTrue case7SourceBlock96KeysPart2Item2 (case7BoolAndTrue case7SourceBlock96KeysPart2Item3 rfl))))

theorem case7SourceBlock96RowsPart3Item0 : case7RowOk ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock96KeysPart3Item0 : decide (((96,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock96RowsPart3Item1 : case7RowOk ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock96KeysPart3Item1 : decide (((96,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock96RowsPart3Item2 : case7RowOk ((96,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock96KeysPart3Item2 : decide (((96,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock96RowsPart3Item3 : case7RowOk ((96,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock96KeysPart3Item3 : decide (((96,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock96RowsPart3 : case7RowsForBlock96Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock96Part3, List.all_cons, List.all_nil, case7SourceBlock96RowsPart3Item0, case7SourceBlock96RowsPart3Item1, case7SourceBlock96RowsPart3Item2, case7SourceBlock96RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock96KeysPart3 :
    case7RowsForBlock96Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock96KeysPart3Item0 (case7BoolAndTrue case7SourceBlock96KeysPart3Item1 (case7BoolAndTrue case7SourceBlock96KeysPart3Item2 (case7BoolAndTrue case7SourceBlock96KeysPart3Item3 rfl))))

private theorem case7SourceBlock96RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry197.2)) && ((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry198.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry203.2))) && (((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 96) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock96RowsPart4Item0 : case7RowOk ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock96KeysPart4Item0 : decide (((96,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock96RowsPart4Item1 : case7RowOk ((96,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock96KeysPart4Item1 : decide (((96,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock96RowsPart4Item2 : case7RowOk ((96,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock96KeysPart4Item2 : decide (((96,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198 (by decide))

theorem case7SourceBlock96RowsPart4Item3 : case7RowOk ((96,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock96KeysPart4Item3 : decide (((96,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203 (by decide))

theorem case7SourceBlock96RowsPart4 : case7RowsForBlock96Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock96Part4, List.all_cons, List.all_nil, case7SourceBlock96RowsPart4Item0, case7SourceBlock96RowsPart4Item1, case7SourceBlock96RowsPart4Item2, case7SourceBlock96RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock96KeysPart4 :
    case7RowsForBlock96Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock96KeysPart4Item0 (case7BoolAndTrue case7SourceBlock96KeysPart4Item1 (case7BoolAndTrue case7SourceBlock96KeysPart4Item2 (case7BoolAndTrue case7SourceBlock96KeysPart4Item3 rfl))))

theorem case7SourceBlock96RowsPart5Item0 : case7RowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock96KeysPart5Item0 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock96RowsPart5Item1 : case7RowOk ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock96KeysPart5Item1 : decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock96RowsPart5Item2 : case7RowOk ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock96KeysPart5Item2 : decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock96RowsPart5Item3 : case7RowOk ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock96RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock96KeysPart5Item3 : decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock96RowsPart5 : case7RowsForBlock96Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock96Part5, List.all_cons, List.all_nil, case7SourceBlock96RowsPart5Item0, case7SourceBlock96RowsPart5Item1, case7SourceBlock96RowsPart5Item2, case7SourceBlock96RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock96KeysPart5 :
    case7RowsForBlock96Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock96KeysPart5Item0 (case7BoolAndTrue case7SourceBlock96KeysPart5Item1 (case7BoolAndTrue case7SourceBlock96KeysPart5Item2 (case7BoolAndTrue case7SourceBlock96KeysPart5Item3 rfl))))

theorem case7SourceBlock96Rows :
    case7RangeCheck case7ActualBlockRowsOK 96 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock96.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock96 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock96RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock96RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock96RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock96RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock96RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock96RowsPart0 p hp

theorem case7SourceBlock96Keys :
    case7RangeCheck case7ActualBlockKeysOK 96 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock96.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock96 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock96KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock96KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock96KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock96KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock96KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock96KeysPart0 p hp


theorem case7SourceBlock97Enum :
    case7RangeCheck case7RowBlockCheck 97 1 = true :=
  case7BoundedRows_check 97 (by decide +kernel)

private theorem case7SourceBlock97RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry171.2)) && ((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry173.2)))) = true := by decide +kernel

theorem case7SourceBlock97RowsPart0Item0 : case7RowOk ((97,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock97KeysPart0Item0 : decide (((97,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock97RowsPart0Item1 : case7RowOk ((97,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock97KeysPart0Item1 : decide (((97,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock97RowsPart0Item2 : case7RowOk ((97,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock97KeysPart0Item2 : decide (((97,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock97RowsPart0Item3 : case7RowOk ((97,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock97KeysPart0Item3 : decide (((97,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock97RowsPart0 : case7RowsForBlock97Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock97Part0, List.all_cons, List.all_nil, case7SourceBlock97RowsPart0Item0, case7SourceBlock97RowsPart0Item1, case7SourceBlock97RowsPart0Item2, case7SourceBlock97RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock97KeysPart0 :
    case7RowsForBlock97Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock97KeysPart0Item0 (case7BoolAndTrue case7SourceBlock97KeysPart0Item1 (case7BoolAndTrue case7SourceBlock97KeysPart0Item2 (case7BoolAndTrue case7SourceBlock97KeysPart0Item3 rfl))))

theorem case7SourceBlock97RowsPart1Item0 : case7RowOk ((97,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock97KeysPart1Item0 : decide (((97,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock97RowsPart1Item1 : case7RowOk ((97,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock97KeysPart1Item1 : decide (((97,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock97RowsPart1Item2 : case7RowOk ((97,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock97KeysPart1Item2 : decide (((97,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock97RowsPart1Item3 : case7RowOk ((97,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock97KeysPart1Item3 : decide (((97,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock97RowsPart1 : case7RowsForBlock97Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock97Part1, List.all_cons, List.all_nil, case7SourceBlock97RowsPart1Item0, case7SourceBlock97RowsPart1Item1, case7SourceBlock97RowsPart1Item2, case7SourceBlock97RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock97KeysPart1 :
    case7RowsForBlock97Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock97KeysPart1Item0 (case7BoolAndTrue case7SourceBlock97KeysPart1Item1 (case7BoolAndTrue case7SourceBlock97KeysPart1Item2 (case7BoolAndTrue case7SourceBlock97KeysPart1Item3 rfl))))

private theorem case7SourceBlock97RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry180.2) && ((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry226.2))) && (((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry228.2)) && ((sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 97) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock97RowsPart2Item0 : case7RowOk ((97,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart2Item0_batch).1).1)
theorem case7SourceBlock97KeysPart2Item0 : decide (((97,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock97RowsPart2Item1 : case7RowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock97KeysPart2Item1 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock97RowsPart2Item2 : case7RowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock97KeysPart2Item2 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock97RowsPart2Item3 : case7RowOk ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock97KeysPart2Item3 : decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock97RowsPart2 : case7RowsForBlock97Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock97Part2, List.all_cons, List.all_nil, case7SourceBlock97RowsPart2Item0, case7SourceBlock97RowsPart2Item1, case7SourceBlock97RowsPart2Item2, case7SourceBlock97RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock97KeysPart2 :
    case7RowsForBlock97Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock97KeysPart2Item0 (case7BoolAndTrue case7SourceBlock97KeysPart2Item1 (case7BoolAndTrue case7SourceBlock97KeysPart2Item2 (case7BoolAndTrue case7SourceBlock97KeysPart2Item3 rfl))))

theorem case7SourceBlock97RowsPart3Item0 : case7RowOk ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock97KeysPart3Item0 : decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock97RowsPart3Item1 : case7RowOk ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock97KeysPart3Item1 : decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock97RowsPart3Item2 : case7RowOk ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock97RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock97KeysPart3Item2 : decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock97RowsPart3 : case7RowsForBlock97Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock97Part3, List.all_cons, List.all_nil, case7SourceBlock97RowsPart3Item0, case7SourceBlock97RowsPart3Item1, case7SourceBlock97RowsPart3Item2, Bool.true_and]

theorem case7SourceBlock97KeysPart3 :
    case7RowsForBlock97Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock97KeysPart3Item0 (case7BoolAndTrue case7SourceBlock97KeysPart3Item1 (case7BoolAndTrue case7SourceBlock97KeysPart3Item2 rfl)))

theorem case7SourceBlock97Rows :
    case7RangeCheck case7ActualBlockRowsOK 97 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock97.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock97 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock97RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock97RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock97RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock97RowsPart0 p hp

theorem case7SourceBlock97Keys :
    case7RangeCheck case7ActualBlockKeysOK 97 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock97.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock97 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock97KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock97KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock97KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock97KeysPart0 p hp


theorem case7SourceBlock98Enum :
    case7RangeCheck case7RowBlockCheck 98 1 = true :=
  case7BoundedRows_check 98 (by decide +kernel)

private theorem case7SourceBlock98RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry171.2))) && (((sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry228.2)))) = true := by decide +kernel

theorem case7SourceBlock98RowsPart0Item0 : case7RowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock98KeysPart0Item0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock98RowsPart0Item1 : case7RowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock98KeysPart0Item1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock98RowsPart0Item2 : case7RowOk ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock98KeysPart0Item2 : decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock98RowsPart0Item3 : case7RowOk ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock98KeysPart0Item3 : decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock98RowsPart0 : case7RowsForBlock98Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock98Part0, List.all_cons, List.all_nil, case7SourceBlock98RowsPart0Item0, case7SourceBlock98RowsPart0Item1, case7SourceBlock98RowsPart0Item2, case7SourceBlock98RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock98KeysPart0 :
    case7RowsForBlock98Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock98KeysPart0Item0 (case7BoolAndTrue case7SourceBlock98KeysPart0Item1 (case7BoolAndTrue case7SourceBlock98KeysPart0Item2 (case7BoolAndTrue case7SourceBlock98KeysPart0Item3 rfl))))

theorem case7SourceBlock98RowsPart1Item0 : case7RowOk ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock98KeysPart1Item0 : decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock98RowsPart1Item1 : case7RowOk ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock98KeysPart1Item1 : decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock98RowsPart1Item2 : case7RowOk ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock98KeysPart1Item2 : decide (((98,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock98RowsPart1Item3 : case7RowOk ((98,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock98KeysPart1Item3 : decide (((98,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock98RowsPart1 : case7RowsForBlock98Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock98Part1, List.all_cons, List.all_nil, case7SourceBlock98RowsPart1Item0, case7SourceBlock98RowsPart1Item1, case7SourceBlock98RowsPart1Item2, case7SourceBlock98RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock98KeysPart1 :
    case7RowsForBlock98Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock98KeysPart1Item0 (case7BoolAndTrue case7SourceBlock98KeysPart1Item1 (case7BoolAndTrue case7SourceBlock98KeysPart1Item2 (case7BoolAndTrue case7SourceBlock98KeysPart1Item3 rfl))))

private theorem case7SourceBlock98RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry233.2) && ((sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 98) case7BEntry237.2)))) = true := by decide +kernel

theorem case7SourceBlock98RowsPart2Item0 : case7RowOk ((98,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart2Item0_batch).1).1)
theorem case7SourceBlock98KeysPart2Item0 : decide (((98,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock98RowsPart2Item1 : case7RowOk ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart2Item0_batch).1).2)
theorem case7SourceBlock98KeysPart2Item1 : decide (((98,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock98RowsPart2Item2 : case7RowOk ((98,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart2Item0_batch).2).1)
theorem case7SourceBlock98KeysPart2Item2 : decide (((98,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock98RowsPart2Item3 : case7RowOk ((98,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock98KeysPart2Item3 : decide (((98,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock98RowsPart2 : case7RowsForBlock98Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock98Part2, List.all_cons, List.all_nil, case7SourceBlock98RowsPart2Item0, case7SourceBlock98RowsPart2Item1, case7SourceBlock98RowsPart2Item2, case7SourceBlock98RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock98KeysPart2 :
    case7RowsForBlock98Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock98KeysPart2Item0 (case7BoolAndTrue case7SourceBlock98KeysPart2Item1 (case7BoolAndTrue case7SourceBlock98KeysPart2Item2 (case7BoolAndTrue case7SourceBlock98KeysPart2Item3 rfl))))

theorem case7SourceBlock98RowsPart3Item0 : case7RowOk ((98,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((98,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock98RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock98KeysPart3Item0 : decide (((98,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((98,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock98RowsPart3 : case7RowsForBlock98Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock98Part3, List.all_cons, List.all_nil, case7SourceBlock98RowsPart3Item0, Bool.true_and]

theorem case7SourceBlock98KeysPart3 :
    case7RowsForBlock98Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock98KeysPart3Item0 rfl)

theorem case7SourceBlock98Rows :
    case7RangeCheck case7ActualBlockRowsOK 98 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock98.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock98 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock98RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock98RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock98RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock98RowsPart0 p hp

theorem case7SourceBlock98Keys :
    case7RangeCheck case7ActualBlockKeysOK 98 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock98.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock98 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock98KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock98KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock98KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock98KeysPart0 p hp


theorem case7SourceBlock99Enum :
    case7RangeCheck case7RowBlockCheck 99 1 = true :=
  case7BoundedRows_check 99 (by decide +kernel)

private theorem case7SourceBlock99RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock99RowsPart0Item0 : case7RowOk ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock99KeysPart0Item0 : decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock99RowsPart0Item1 : case7RowOk ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock99KeysPart0Item1 : decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock99RowsPart0Item2 : case7RowOk ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock99KeysPart0Item2 : decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock99RowsPart0Item3 : case7RowOk ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock99KeysPart0Item3 : decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock99RowsPart0 : case7RowsForBlock99Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock99Part0, List.all_cons, List.all_nil, case7SourceBlock99RowsPart0Item0, case7SourceBlock99RowsPart0Item1, case7SourceBlock99RowsPart0Item2, case7SourceBlock99RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock99KeysPart0 :
    case7RowsForBlock99Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock99KeysPart0Item0 (case7BoolAndTrue case7SourceBlock99KeysPart0Item1 (case7BoolAndTrue case7SourceBlock99KeysPart0Item2 (case7BoolAndTrue case7SourceBlock99KeysPart0Item3 rfl))))

theorem case7SourceBlock99RowsPart1Item0 : case7RowOk ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock99KeysPart1Item0 : decide (((99,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock99RowsPart1Item1 : case7RowOk ((99,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock99KeysPart1Item1 : decide (((99,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock99RowsPart1Item2 : case7RowOk ((99,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock99KeysPart1Item2 : decide (((99,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock99RowsPart1Item3 : case7RowOk ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock99KeysPart1Item3 : decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock99RowsPart1 : case7RowsForBlock99Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock99Part1, List.all_cons, List.all_nil, case7SourceBlock99RowsPart1Item0, case7SourceBlock99RowsPart1Item1, case7SourceBlock99RowsPart1Item2, case7SourceBlock99RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock99KeysPart1 :
    case7RowsForBlock99Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock99KeysPart1Item0 (case7BoolAndTrue case7SourceBlock99KeysPart1Item1 (case7BoolAndTrue case7SourceBlock99KeysPart1Item2 (case7BoolAndTrue case7SourceBlock99KeysPart1Item3 rfl))))

private theorem case7SourceBlock99RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry233.2) && ((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry235.2))) && ((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry237.2) && ((sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry238.2) && (sparseRow (case7LookupBlock case7BlockCache 99) case7BEntry246.2)))) = true := by decide +kernel

theorem case7SourceBlock99RowsPart2Item0 : case7RowOk ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart2Item0_batch).1).1)
theorem case7SourceBlock99KeysPart2Item0 : decide (((99,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock99RowsPart2Item1 : case7RowOk ((99,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock99KeysPart2Item1 : decide (((99,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock99RowsPart2Item2 : case7RowOk ((99,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock99KeysPart2Item2 : decide (((99,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock99RowsPart2Item3 : case7RowOk ((99,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart2Item0_batch).2).1)
theorem case7SourceBlock99KeysPart2Item3 : decide (((99,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock99RowsPart2 : case7RowsForBlock99Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock99Part2, List.all_cons, List.all_nil, case7SourceBlock99RowsPart2Item0, case7SourceBlock99RowsPart2Item1, case7SourceBlock99RowsPart2Item2, case7SourceBlock99RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock99KeysPart2 :
    case7RowsForBlock99Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock99KeysPart2Item0 (case7BoolAndTrue case7SourceBlock99KeysPart2Item1 (case7BoolAndTrue case7SourceBlock99KeysPart2Item2 (case7BoolAndTrue case7SourceBlock99KeysPart2Item3 rfl))))

theorem case7SourceBlock99RowsPart3Item0 : case7RowOk ((99,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock99KeysPart3Item0 : decide (((99,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock99RowsPart3Item1 : case7RowOk ((99,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((99,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock99RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock99KeysPart3Item1 : decide (((99,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((99,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock99RowsPart3 : case7RowsForBlock99Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock99Part3, List.all_cons, List.all_nil, case7SourceBlock99RowsPart3Item0, case7SourceBlock99RowsPart3Item1, Bool.true_and]

theorem case7SourceBlock99KeysPart3 :
    case7RowsForBlock99Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((99,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock99KeysPart3Item0 (case7BoolAndTrue case7SourceBlock99KeysPart3Item1 rfl))

theorem case7SourceBlock99Rows :
    case7RangeCheck case7ActualBlockRowsOK 99 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock99.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock99 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock99RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock99RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock99RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock99RowsPart0 p hp

theorem case7SourceBlock99Keys :
    case7RangeCheck case7ActualBlockKeysOK 99 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock99.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock99 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock99KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock99KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock99KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock99KeysPart0 p hp


theorem case7SourceBlock100Enum :
    case7RangeCheck case7RowBlockCheck 100 1 = true :=
  case7BoundedRows_check 100 (by decide +kernel)

private theorem case7SourceBlock100RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry231.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock100RowsPart0Item0 : case7RowOk ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock100KeysPart0Item0 : decide (((100,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock100RowsPart0Item1 : case7RowOk ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock100KeysPart0Item1 : decide (((100,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock100RowsPart0Item2 : case7RowOk ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock100KeysPart0Item2 : decide (((100,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock100RowsPart0Item3 : case7RowOk ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock100KeysPart0Item3 : decide (((100,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock100RowsPart0 : case7RowsForBlock100Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock100Part0, List.all_cons, List.all_nil, case7SourceBlock100RowsPart0Item0, case7SourceBlock100RowsPart0Item1, case7SourceBlock100RowsPart0Item2, case7SourceBlock100RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock100KeysPart0 :
    case7RowsForBlock100Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock100KeysPart0Item0 (case7BoolAndTrue case7SourceBlock100KeysPart0Item1 (case7BoolAndTrue case7SourceBlock100KeysPart0Item2 (case7BoolAndTrue case7SourceBlock100KeysPart0Item3 rfl))))

theorem case7SourceBlock100RowsPart1Item0 : case7RowOk ((100,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock100KeysPart1Item0 : decide (((100,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock100RowsPart1Item1 : case7RowOk ((100,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock100KeysPart1Item1 : decide (((100,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock100RowsPart1Item2 : case7RowOk ((100,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock100KeysPart1Item2 : decide (((100,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock100RowsPart1Item3 : case7RowOk ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock100KeysPart1Item3 : decide (((100,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock100RowsPart1 : case7RowsForBlock100Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock100Part1, List.all_cons, List.all_nil, case7SourceBlock100RowsPart1Item0, case7SourceBlock100RowsPart1Item1, case7SourceBlock100RowsPart1Item2, case7SourceBlock100RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock100KeysPart1 :
    case7RowsForBlock100Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock100KeysPart1Item0 (case7BoolAndTrue case7SourceBlock100KeysPart1Item1 (case7BoolAndTrue case7SourceBlock100KeysPart1Item2 (case7BoolAndTrue case7SourceBlock100KeysPart1Item3 rfl))))

private theorem case7SourceBlock100RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry234.2)) && ((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry236.2))) && (((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry238.2)) && ((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry240.2)))) = true := by decide +kernel

theorem case7SourceBlock100RowsPart2Item0 : case7RowOk ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock100KeysPart2Item0 : decide (((100,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock100RowsPart2Item1 : case7RowOk ((100,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock100KeysPart2Item1 : decide (((100,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock100RowsPart2Item2 : case7RowOk ((100,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock100KeysPart2Item2 : decide (((100,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock100RowsPart2Item3 : case7RowOk ((100,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock100KeysPart2Item3 : decide (((100,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock100RowsPart2 : case7RowsForBlock100Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock100Part2, List.all_cons, List.all_nil, case7SourceBlock100RowsPart2Item0, case7SourceBlock100RowsPart2Item1, case7SourceBlock100RowsPart2Item2, case7SourceBlock100RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock100KeysPart2 :
    case7RowsForBlock100Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock100KeysPart2Item0 (case7BoolAndTrue case7SourceBlock100KeysPart2Item1 (case7BoolAndTrue case7SourceBlock100KeysPart2Item2 (case7BoolAndTrue case7SourceBlock100KeysPart2Item3 rfl))))

theorem case7SourceBlock100RowsPart3Item0 : case7RowOk ((100,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock100KeysPart3Item0 : decide (((100,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock100RowsPart3Item1 : case7RowOk ((100,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock100KeysPart3Item1 : decide (((100,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock100RowsPart3Item2 : case7RowOk ((100,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock100KeysPart3Item2 : decide (((100,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock100RowsPart3Item3 : case7RowOk ((100,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock100KeysPart3Item3 : decide (((100,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock100RowsPart3 : case7RowsForBlock100Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock100Part3, List.all_cons, List.all_nil, case7SourceBlock100RowsPart3Item0, case7SourceBlock100RowsPart3Item1, case7SourceBlock100RowsPart3Item2, case7SourceBlock100RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock100KeysPart3 :
    case7RowsForBlock100Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock100KeysPart3Item0 (case7BoolAndTrue case7SourceBlock100KeysPart3Item1 (case7BoolAndTrue case7SourceBlock100KeysPart3Item2 (case7BoolAndTrue case7SourceBlock100KeysPart3Item3 rfl))))

private theorem case7SourceBlock100RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry253.2)) && ((sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 100) case7BEntry255.2))) = true := by decide +kernel

theorem case7SourceBlock100RowsPart4Item0 : case7RowOk ((100,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart4Item0_batch).1).1)
theorem case7SourceBlock100KeysPart4Item0 : decide (((100,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock100RowsPart4Item1 : case7RowOk ((100,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart4Item0_batch).1).2)
theorem case7SourceBlock100KeysPart4Item1 : decide (((100,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock100RowsPart4Item2 : case7RowOk ((100,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart4Item0_batch).2).1)
theorem case7SourceBlock100KeysPart4Item2 : decide (((100,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock100RowsPart4Item3 : case7RowOk ((100,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((100,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock100RowsPart4Item0_batch).2).2)
theorem case7SourceBlock100KeysPart4Item3 : decide (((100,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((100,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock100RowsPart4 : case7RowsForBlock100Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock100Part4, List.all_cons, List.all_nil, case7SourceBlock100RowsPart4Item0, case7SourceBlock100RowsPart4Item1, case7SourceBlock100RowsPart4Item2, case7SourceBlock100RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock100KeysPart4 :
    case7RowsForBlock100Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((100,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock100KeysPart4Item0 (case7BoolAndTrue case7SourceBlock100KeysPart4Item1 (case7BoolAndTrue case7SourceBlock100KeysPart4Item2 (case7BoolAndTrue case7SourceBlock100KeysPart4Item3 rfl))))

theorem case7SourceBlock100Rows :
    case7RangeCheck case7ActualBlockRowsOK 100 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock100.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock100 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock100RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock100RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock100RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock100RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock100RowsPart0 p hp

theorem case7SourceBlock100Keys :
    case7RangeCheck case7ActualBlockKeysOK 100 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock100.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock100 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock100KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock100KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock100KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock100KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock100KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
