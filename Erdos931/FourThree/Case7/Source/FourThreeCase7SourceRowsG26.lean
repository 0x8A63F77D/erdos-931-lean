module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock84Enum :
    case7RangeCheck case7RowBlockCheck 84 1 = true :=
  case7BoundedRows_check 84 (by decide +kernel)

private theorem case7SourceBlock84RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry167.2)))) = true := by decide +kernel

theorem case7SourceBlock84RowsPart0Item0 : case7RowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock84KeysPart0Item0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock84RowsPart0Item1 : case7RowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock84KeysPart0Item1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock84RowsPart0Item2 : case7RowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock84KeysPart0Item2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock84RowsPart0Item3 : case7RowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock84KeysPart0Item3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock84RowsPart0 : case7RowsForBlock84Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part0, List.all_cons, List.all_nil, case7SourceBlock84RowsPart0Item0, case7SourceBlock84RowsPart0Item1, case7SourceBlock84RowsPart0Item2, case7SourceBlock84RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart0 :
    case7RowsForBlock84Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart0Item0 (case7BoolAndTrue case7SourceBlock84KeysPart0Item1 (case7BoolAndTrue case7SourceBlock84KeysPart0Item2 (case7BoolAndTrue case7SourceBlock84KeysPart0Item3 rfl))))

theorem case7SourceBlock84RowsPart1Item0 : case7RowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock84KeysPart1Item0 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock84RowsPart1Item1 : case7RowOk ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock84KeysPart1Item1 : decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock84RowsPart1Item2 : case7RowOk ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock84KeysPart1Item2 : decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock84RowsPart1Item3 : case7RowOk ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock84KeysPart1Item3 : decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167 (by decide))

theorem case7SourceBlock84RowsPart1 : case7RowsForBlock84Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part1, List.all_cons, List.all_nil, case7SourceBlock84RowsPart1Item0, case7SourceBlock84RowsPart1Item1, case7SourceBlock84RowsPart1Item2, case7SourceBlock84RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart1 :
    case7RowsForBlock84Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart1Item0 (case7BoolAndTrue case7SourceBlock84KeysPart1Item1 (case7BoolAndTrue case7SourceBlock84KeysPart1Item2 (case7BoolAndTrue case7SourceBlock84KeysPart1Item3 rfl))))

private theorem case7SourceBlock84RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry168.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry171.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry173.2))) && (((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry174.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry175.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry176.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry177.2)))) = true := by decide +kernel

theorem case7SourceBlock84RowsPart2Item0 : case7RowOk ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock84KeysPart2Item0 : decide (((84,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168 (by decide))

theorem case7SourceBlock84RowsPart2Item1 : case7RowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock84KeysPart2Item1 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock84RowsPart2Item2 : case7RowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock84KeysPart2Item2 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock84RowsPart2Item3 : case7RowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock84KeysPart2Item3 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock84RowsPart2 : case7RowsForBlock84Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part2, List.all_cons, List.all_nil, case7SourceBlock84RowsPart2Item0, case7SourceBlock84RowsPart2Item1, case7SourceBlock84RowsPart2Item2, case7SourceBlock84RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart2 :
    case7RowsForBlock84Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart2Item0 (case7BoolAndTrue case7SourceBlock84KeysPart2Item1 (case7BoolAndTrue case7SourceBlock84KeysPart2Item2 (case7BoolAndTrue case7SourceBlock84KeysPart2Item3 rfl))))

theorem case7SourceBlock84RowsPart3Item0 : case7RowOk ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock84KeysPart3Item0 : decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock84RowsPart3Item1 : case7RowOk ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock84KeysPart3Item1 : decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock84RowsPart3Item2 : case7RowOk ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock84KeysPart3Item2 : decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176 (by decide))

theorem case7SourceBlock84RowsPart3Item3 : case7RowOk ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock84KeysPart3Item3 : decide (((84,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177 (by decide))

theorem case7SourceBlock84RowsPart3 : case7RowsForBlock84Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part3, List.all_cons, List.all_nil, case7SourceBlock84RowsPart3Item0, case7SourceBlock84RowsPart3Item1, case7SourceBlock84RowsPart3Item2, case7SourceBlock84RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart3 :
    case7RowsForBlock84Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart3Item0 (case7BoolAndTrue case7SourceBlock84KeysPart3Item1 (case7BoolAndTrue case7SourceBlock84KeysPart3Item2 (case7BoolAndTrue case7SourceBlock84KeysPart3Item3 rfl))))

private theorem case7SourceBlock84RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry181.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry183.2))) && (((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry184.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry187.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry188.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry189.2)))) = true := by decide +kernel

theorem case7SourceBlock84RowsPart4Item0 : case7RowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock84KeysPart4Item0 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock84RowsPart4Item1 : case7RowOk ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock84KeysPart4Item1 : decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock84RowsPart4Item2 : case7RowOk ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock84KeysPart4Item2 : decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock84RowsPart4Item3 : case7RowOk ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock84KeysPart4Item3 : decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183 (by decide))

theorem case7SourceBlock84RowsPart4 : case7RowsForBlock84Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part4, List.all_cons, List.all_nil, case7SourceBlock84RowsPart4Item0, case7SourceBlock84RowsPart4Item1, case7SourceBlock84RowsPart4Item2, case7SourceBlock84RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart4 :
    case7RowsForBlock84Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart4Item0 (case7BoolAndTrue case7SourceBlock84KeysPart4Item1 (case7BoolAndTrue case7SourceBlock84KeysPart4Item2 (case7BoolAndTrue case7SourceBlock84KeysPart4Item3 rfl))))

theorem case7SourceBlock84RowsPart5Item0 : case7RowOk ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock84KeysPart5Item0 : decide (((84,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184 (by decide))

theorem case7SourceBlock84RowsPart5Item1 : case7RowOk ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock84KeysPart5Item1 : decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock84RowsPart5Item2 : case7RowOk ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock84KeysPart5Item2 : decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188 (by decide))

theorem case7SourceBlock84RowsPart5Item3 : case7RowOk ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock84KeysPart5Item3 : decide (((84,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189 (by decide))

theorem case7SourceBlock84RowsPart5 : case7RowsForBlock84Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part5, List.all_cons, List.all_nil, case7SourceBlock84RowsPart5Item0, case7SourceBlock84RowsPart5Item1, case7SourceBlock84RowsPart5Item2, case7SourceBlock84RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart5 :
    case7RowsForBlock84Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart5Item0 (case7BoolAndTrue case7SourceBlock84KeysPart5Item1 (case7BoolAndTrue case7SourceBlock84KeysPart5Item2 (case7BoolAndTrue case7SourceBlock84KeysPart5Item3 rfl))))

private theorem case7SourceBlock84RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry192.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry196.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry197.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry198.2))) && (((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry199.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry200.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry203.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry204.2)))) = true := by decide +kernel

theorem case7SourceBlock84RowsPart6Item0 : case7RowOk ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock84KeysPart6Item0 : decide (((84,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192 (by decide))

theorem case7SourceBlock84RowsPart6Item1 : case7RowOk ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock84KeysPart6Item1 : decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock84RowsPart6Item2 : case7RowOk ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock84KeysPart6Item2 : decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock84RowsPart6Item3 : case7RowOk ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock84KeysPart6Item3 : decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198 (by decide))

theorem case7SourceBlock84RowsPart6 : case7RowsForBlock84Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part6, List.all_cons, List.all_nil, case7SourceBlock84RowsPart6Item0, case7SourceBlock84RowsPart6Item1, case7SourceBlock84RowsPart6Item2, case7SourceBlock84RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart6 :
    case7RowsForBlock84Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart6Item0 (case7BoolAndTrue case7SourceBlock84KeysPart6Item1 (case7BoolAndTrue case7SourceBlock84KeysPart6Item2 (case7BoolAndTrue case7SourceBlock84KeysPart6Item3 rfl))))

theorem case7SourceBlock84RowsPart7Item0 : case7RowOk ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock84KeysPart7Item0 : decide (((84,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199 (by decide))

theorem case7SourceBlock84RowsPart7Item1 : case7RowOk ((84,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry200 case7BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock84KeysPart7Item1 : decide (((84,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry200 case7BEntryMem200 (by decide))

theorem case7SourceBlock84RowsPart7Item2 : case7RowOk ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock84KeysPart7Item2 : decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203 (by decide))

theorem case7SourceBlock84RowsPart7Item3 : case7RowOk ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock84KeysPart7Item3 : decide (((84,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204 (by decide))

theorem case7SourceBlock84RowsPart7 : case7RowsForBlock84Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part7, List.all_cons, List.all_nil, case7SourceBlock84RowsPart7Item0, case7SourceBlock84RowsPart7Item1, case7SourceBlock84RowsPart7Item2, case7SourceBlock84RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart7 :
    case7RowsForBlock84Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart7Item0 (case7BoolAndTrue case7SourceBlock84KeysPart7Item1 (case7BoolAndTrue case7SourceBlock84KeysPart7Item2 (case7BoolAndTrue case7SourceBlock84KeysPart7Item3 rfl))))

private theorem case7SourceBlock84RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry205.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry208.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry212.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry216.2))) && (((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry228.2)))) = true := by decide +kernel

theorem case7SourceBlock84RowsPart8Item0 : case7RowOk ((84,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry205 case7BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock84KeysPart8Item0 : decide (((84,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry205 case7BEntryMem205 (by decide))

theorem case7SourceBlock84RowsPart8Item1 : case7RowOk ((84,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry208 case7BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock84KeysPart8Item1 : decide (((84,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry208 case7BEntryMem208 (by decide))

theorem case7SourceBlock84RowsPart8Item2 : case7RowOk ((84,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry212 case7BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock84KeysPart8Item2 : decide (((84,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry212 case7BEntryMem212 (by decide))

theorem case7SourceBlock84RowsPart8Item3 : case7RowOk ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock84KeysPart8Item3 : decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216 (by decide))

theorem case7SourceBlock84RowsPart8 : case7RowsForBlock84Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part8, List.all_cons, List.all_nil, case7SourceBlock84RowsPart8Item0, case7SourceBlock84RowsPart8Item1, case7SourceBlock84RowsPart8Item2, case7SourceBlock84RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart8 :
    case7RowsForBlock84Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart8Item0 (case7BoolAndTrue case7SourceBlock84KeysPart8Item1 (case7BoolAndTrue case7SourceBlock84KeysPart8Item2 (case7BoolAndTrue case7SourceBlock84KeysPart8Item3 rfl))))

theorem case7SourceBlock84RowsPart9Item0 : case7RowOk ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock84KeysPart9Item0 : decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock84RowsPart9Item1 : case7RowOk ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock84KeysPart9Item1 : decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock84RowsPart9Item2 : case7RowOk ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock84KeysPart9Item2 : decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock84RowsPart9Item3 : case7RowOk ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock84KeysPart9Item3 : decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock84RowsPart9 : case7RowsForBlock84Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part9, List.all_cons, List.all_nil, case7SourceBlock84RowsPart9Item0, case7SourceBlock84RowsPart9Item1, case7SourceBlock84RowsPart9Item2, case7SourceBlock84RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart9 :
    case7RowsForBlock84Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart9Item0 (case7BoolAndTrue case7SourceBlock84KeysPart9Item1 (case7BoolAndTrue case7SourceBlock84KeysPart9Item2 (case7BoolAndTrue case7SourceBlock84KeysPart9Item3 rfl))))

private theorem case7SourceBlock84RowsPart10Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry233.2) && ((sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 84) case7BEntry237.2)))) = true := by decide +kernel

theorem case7SourceBlock84RowsPart10Item0 : case7RowOk ((84,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart10Item0_batch).1).1)
theorem case7SourceBlock84KeysPart10Item0 : decide (((84,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock84RowsPart10Item1 : case7RowOk ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart10Item0_batch).1).2)
theorem case7SourceBlock84KeysPart10Item1 : decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock84RowsPart10Item2 : case7RowOk ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart10Item0_batch).2).1)
theorem case7SourceBlock84KeysPart10Item2 : decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock84RowsPart10Item3 : case7RowOk ((84,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock84KeysPart10Item3 : decide (((84,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock84RowsPart10 : case7RowsForBlock84Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part10, List.all_cons, List.all_nil, case7SourceBlock84RowsPart10Item0, case7SourceBlock84RowsPart10Item1, case7SourceBlock84RowsPart10Item2, case7SourceBlock84RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock84KeysPart10 :
    case7RowsForBlock84Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart10Item0 (case7BoolAndTrue case7SourceBlock84KeysPart10Item1 (case7BoolAndTrue case7SourceBlock84KeysPart10Item2 (case7BoolAndTrue case7SourceBlock84KeysPart10Item3 rfl))))

theorem case7SourceBlock84RowsPart11Item0 : case7RowOk ((84,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((84,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock84RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock84KeysPart11Item0 : decide (((84,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((84,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock84RowsPart11 : case7RowsForBlock84Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock84Part11, List.all_cons, List.all_nil, case7SourceBlock84RowsPart11Item0, Bool.true_and]

theorem case7SourceBlock84KeysPart11 :
    case7RowsForBlock84Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock84KeysPart11Item0 rfl)

theorem case7SourceBlock84Rows :
    case7RangeCheck case7ActualBlockRowsOK 84 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock84.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock84RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock84RowsPart0 p hp

theorem case7SourceBlock84Keys :
    case7RangeCheck case7ActualBlockKeysOK 84 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock84.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock84KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock84KeysPart0 p hp


theorem case7SourceBlock85Enum :
    case7RangeCheck case7RowBlockCheck 85 1 = true :=
  case7BoundedRows_check 85 (by decide +kernel)

private theorem case7SourceBlock85RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry171.2)))) = true := by decide +kernel

theorem case7SourceBlock85RowsPart0Item0 : case7RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock85KeysPart0Item0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock85RowsPart0Item1 : case7RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock85KeysPart0Item1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock85RowsPart0Item2 : case7RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock85KeysPart0Item2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock85RowsPart0Item3 : case7RowOk ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock85KeysPart0Item3 : decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock85RowsPart0 : case7RowsForBlock85Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part0, List.all_cons, List.all_nil, case7SourceBlock85RowsPart0Item0, case7SourceBlock85RowsPart0Item1, case7SourceBlock85RowsPart0Item2, case7SourceBlock85RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock85KeysPart0 :
    case7RowsForBlock85Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart0Item0 (case7BoolAndTrue case7SourceBlock85KeysPart0Item1 (case7BoolAndTrue case7SourceBlock85KeysPart0Item2 (case7BoolAndTrue case7SourceBlock85KeysPart0Item3 rfl))))

theorem case7SourceBlock85RowsPart1Item0 : case7RowOk ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock85KeysPart1Item0 : decide (((85,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock85RowsPart1Item1 : case7RowOk ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock85KeysPart1Item1 : decide (((85,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock85RowsPart1Item2 : case7RowOk ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock85KeysPart1Item2 : decide (((85,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock85RowsPart1Item3 : case7RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock85KeysPart1Item3 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock85RowsPart1 : case7RowsForBlock85Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part1, List.all_cons, List.all_nil, case7SourceBlock85RowsPart1Item0, case7SourceBlock85RowsPart1Item1, case7SourceBlock85RowsPart1Item2, case7SourceBlock85RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock85KeysPart1 :
    case7RowsForBlock85Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart1Item0 (case7BoolAndTrue case7SourceBlock85KeysPart1Item1 (case7BoolAndTrue case7SourceBlock85KeysPart1Item2 (case7BoolAndTrue case7SourceBlock85KeysPart1Item3 rfl))))

private theorem case7SourceBlock85RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry173.2)) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry174.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry175.2))) && (((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry181.2)) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry187.2)))) = true := by decide +kernel

theorem case7SourceBlock85RowsPart2Item0 : case7RowOk ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock85KeysPart2Item0 : decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock85RowsPart2Item1 : case7RowOk ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock85KeysPart2Item1 : decide (((85,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock85RowsPart2Item2 : case7RowOk ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock85KeysPart2Item2 : decide (((85,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock85RowsPart2Item3 : case7RowOk ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock85KeysPart2Item3 : decide (((85,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock85RowsPart2 : case7RowsForBlock85Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part2, List.all_cons, List.all_nil, case7SourceBlock85RowsPart2Item0, case7SourceBlock85RowsPart2Item1, case7SourceBlock85RowsPart2Item2, case7SourceBlock85RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock85KeysPart2 :
    case7RowsForBlock85Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart2Item0 (case7BoolAndTrue case7SourceBlock85KeysPart2Item1 (case7BoolAndTrue case7SourceBlock85KeysPart2Item2 (case7BoolAndTrue case7SourceBlock85KeysPart2Item3 rfl))))

theorem case7SourceBlock85RowsPart3Item0 : case7RowOk ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock85KeysPart3Item0 : decide (((85,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock85RowsPart3Item1 : case7RowOk ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock85KeysPart3Item1 : decide (((85,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock85RowsPart3Item2 : case7RowOk ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock85KeysPart3Item2 : decide (((85,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock85RowsPart3Item3 : case7RowOk ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock85KeysPart3Item3 : decide (((85,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock85RowsPart3 : case7RowsForBlock85Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part3, List.all_cons, List.all_nil, case7SourceBlock85RowsPart3Item0, case7SourceBlock85RowsPart3Item1, case7SourceBlock85RowsPart3Item2, case7SourceBlock85RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock85KeysPart3 :
    case7RowsForBlock85Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart3Item0 (case7BoolAndTrue case7SourceBlock85KeysPart3Item1 (case7BoolAndTrue case7SourceBlock85KeysPart3Item2 (case7BoolAndTrue case7SourceBlock85KeysPart3Item3 rfl))))

private theorem case7SourceBlock85RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry232.2)))) = true := by decide +kernel

theorem case7SourceBlock85RowsPart4Item0 : case7RowOk ((85,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock85KeysPart4Item0 : decide (((85,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock85RowsPart4Item1 : case7RowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock85KeysPart4Item1 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock85RowsPart4Item2 : case7RowOk ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock85KeysPart4Item2 : decide (((85,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock85RowsPart4Item3 : case7RowOk ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock85KeysPart4Item3 : decide (((85,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock85RowsPart4 : case7RowsForBlock85Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part4, List.all_cons, List.all_nil, case7SourceBlock85RowsPart4Item0, case7SourceBlock85RowsPart4Item1, case7SourceBlock85RowsPart4Item2, case7SourceBlock85RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock85KeysPart4 :
    case7RowsForBlock85Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart4Item0 (case7BoolAndTrue case7SourceBlock85KeysPart4Item1 (case7BoolAndTrue case7SourceBlock85KeysPart4Item2 (case7BoolAndTrue case7SourceBlock85KeysPart4Item3 rfl))))

theorem case7SourceBlock85RowsPart5Item0 : case7RowOk ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock85KeysPart5Item0 : decide (((85,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock85RowsPart5Item1 : case7RowOk ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock85KeysPart5Item1 : decide (((85,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock85RowsPart5Item2 : case7RowOk ((85,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock85KeysPart5Item2 : decide (((85,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock85RowsPart5Item3 : case7RowOk ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock85KeysPart5Item3 : decide (((85,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock85RowsPart5 : case7RowsForBlock85Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part5, List.all_cons, List.all_nil, case7SourceBlock85RowsPart5Item0, case7SourceBlock85RowsPart5Item1, case7SourceBlock85RowsPart5Item2, case7SourceBlock85RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock85KeysPart5 :
    case7RowsForBlock85Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart5Item0 (case7BoolAndTrue case7SourceBlock85KeysPart5Item1 (case7BoolAndTrue case7SourceBlock85KeysPart5Item2 (case7BoolAndTrue case7SourceBlock85KeysPart5Item3 rfl))))

private theorem case7SourceBlock85RowsPart6Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry234.2)) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry235.2) && ((sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 85) case7BEntry238.2)))) = true := by decide +kernel

theorem case7SourceBlock85RowsPart6Item0 : case7RowOk ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart6Item0_batch).1).1)
theorem case7SourceBlock85KeysPart6Item0 : decide (((85,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock85RowsPart6Item1 : case7RowOk ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart6Item0_batch).1).2)
theorem case7SourceBlock85KeysPart6Item1 : decide (((85,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock85RowsPart6Item2 : case7RowOk ((85,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart6Item0_batch).2).1)
theorem case7SourceBlock85KeysPart6Item2 : decide (((85,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock85RowsPart6Item3 : case7RowOk ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock85KeysPart6Item3 : decide (((85,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock85RowsPart6 : case7RowsForBlock85Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part6, List.all_cons, List.all_nil, case7SourceBlock85RowsPart6Item0, case7SourceBlock85RowsPart6Item1, case7SourceBlock85RowsPart6Item2, case7SourceBlock85RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock85KeysPart6 :
    case7RowsForBlock85Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart6Item0 (case7BoolAndTrue case7SourceBlock85KeysPart6Item1 (case7BoolAndTrue case7SourceBlock85KeysPart6Item2 (case7BoolAndTrue case7SourceBlock85KeysPart6Item3 rfl))))

theorem case7SourceBlock85RowsPart7Item0 : case7RowOk ((85,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((85,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock85RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock85KeysPart7Item0 : decide (((85,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((85,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock85RowsPart7 : case7RowsForBlock85Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock85Part7, List.all_cons, List.all_nil, case7SourceBlock85RowsPart7Item0, Bool.true_and]

theorem case7SourceBlock85KeysPart7 :
    case7RowsForBlock85Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock85KeysPart7Item0 rfl)

theorem case7SourceBlock85Rows :
    case7RangeCheck case7ActualBlockRowsOK 85 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock85.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock85 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock85RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock85RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock85RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock85RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock85RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock85RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock85RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock85RowsPart0 p hp

theorem case7SourceBlock85Keys :
    case7RangeCheck case7ActualBlockKeysOK 85 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock85.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock85 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock85KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock85KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock85KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock85KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock85KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock85KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock85KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock85KeysPart0 p hp


theorem case7SourceBlock86Enum :
    case7RangeCheck case7RowBlockCheck 86 1 = true :=
  case7BoundedRows_check 86 (by decide +kernel)

private theorem case7SourceBlock86RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry171.2)) && ((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry173.2)))) = true := by decide +kernel

theorem case7SourceBlock86RowsPart0Item0 : case7RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock86KeysPart0Item0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock86RowsPart0Item1 : case7RowOk ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock86KeysPart0Item1 : decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock86RowsPart0Item2 : case7RowOk ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock86KeysPart0Item2 : decide (((86,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock86RowsPart0Item3 : case7RowOk ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock86KeysPart0Item3 : decide (((86,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock86RowsPart0 : case7RowsForBlock86Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock86Part0, List.all_cons, List.all_nil, case7SourceBlock86RowsPart0Item0, case7SourceBlock86RowsPart0Item1, case7SourceBlock86RowsPart0Item2, case7SourceBlock86RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock86KeysPart0 :
    case7RowsForBlock86Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock86KeysPart0Item0 (case7BoolAndTrue case7SourceBlock86KeysPart0Item1 (case7BoolAndTrue case7SourceBlock86KeysPart0Item2 (case7BoolAndTrue case7SourceBlock86KeysPart0Item3 rfl))))

theorem case7SourceBlock86RowsPart1Item0 : case7RowOk ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock86KeysPart1Item0 : decide (((86,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock86RowsPart1Item1 : case7RowOk ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock86KeysPart1Item1 : decide (((86,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock86RowsPart1Item2 : case7RowOk ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock86KeysPart1Item2 : decide (((86,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock86RowsPart1Item3 : case7RowOk ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock86KeysPart1Item3 : decide (((86,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock86RowsPart1 : case7RowsForBlock86Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock86Part1, List.all_cons, List.all_nil, case7SourceBlock86RowsPart1Item0, case7SourceBlock86RowsPart1Item1, case7SourceBlock86RowsPart1Item2, case7SourceBlock86RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock86KeysPart1 :
    case7RowsForBlock86Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock86KeysPart1Item0 (case7BoolAndTrue case7SourceBlock86KeysPart1Item1 (case7BoolAndTrue case7SourceBlock86KeysPart1Item2 (case7BoolAndTrue case7SourceBlock86KeysPart1Item3 rfl))))

private theorem case7SourceBlock86RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry231.2)))) = true := by decide +kernel

theorem case7SourceBlock86RowsPart2Item0 : case7RowOk ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock86KeysPart2Item0 : decide (((86,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock86RowsPart2Item1 : case7RowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock86KeysPart2Item1 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock86RowsPart2Item2 : case7RowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock86KeysPart2Item2 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock86RowsPart2Item3 : case7RowOk ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock86KeysPart2Item3 : decide (((86,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock86RowsPart2 : case7RowsForBlock86Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock86Part2, List.all_cons, List.all_nil, case7SourceBlock86RowsPart2Item0, case7SourceBlock86RowsPart2Item1, case7SourceBlock86RowsPart2Item2, case7SourceBlock86RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock86KeysPart2 :
    case7RowsForBlock86Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock86KeysPart2Item0 (case7BoolAndTrue case7SourceBlock86KeysPart2Item1 (case7BoolAndTrue case7SourceBlock86KeysPart2Item2 (case7BoolAndTrue case7SourceBlock86KeysPart2Item3 rfl))))

theorem case7SourceBlock86RowsPart3Item0 : case7RowOk ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock86KeysPart3Item0 : decide (((86,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock86RowsPart3Item1 : case7RowOk ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock86KeysPart3Item1 : decide (((86,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock86RowsPart3Item2 : case7RowOk ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock86KeysPart3Item2 : decide (((86,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock86RowsPart3Item3 : case7RowOk ((86,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock86KeysPart3Item3 : decide (((86,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock86RowsPart3 : case7RowsForBlock86Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock86Part3, List.all_cons, List.all_nil, case7SourceBlock86RowsPart3Item0, case7SourceBlock86RowsPart3Item1, case7SourceBlock86RowsPart3Item2, case7SourceBlock86RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock86KeysPart3 :
    case7RowsForBlock86Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock86KeysPart3Item0 (case7BoolAndTrue case7SourceBlock86KeysPart3Item1 (case7BoolAndTrue case7SourceBlock86KeysPart3Item2 (case7BoolAndTrue case7SourceBlock86KeysPart3Item3 rfl))))

private theorem case7SourceBlock86RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry233.2)) && ((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry235.2))) && (((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry237.2)) && ((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry238.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry239.2)))) = true := by decide +kernel

theorem case7SourceBlock86RowsPart4Item0 : case7RowOk ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock86KeysPart4Item0 : decide (((86,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock86RowsPart4Item1 : case7RowOk ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock86KeysPart4Item1 : decide (((86,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock86RowsPart4Item2 : case7RowOk ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock86KeysPart4Item2 : decide (((86,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock86RowsPart4Item3 : case7RowOk ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock86KeysPart4Item3 : decide (((86,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock86RowsPart4 : case7RowsForBlock86Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock86Part4, List.all_cons, List.all_nil, case7SourceBlock86RowsPart4Item0, case7SourceBlock86RowsPart4Item1, case7SourceBlock86RowsPart4Item2, case7SourceBlock86RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock86KeysPart4 :
    case7RowsForBlock86Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock86KeysPart4Item0 (case7BoolAndTrue case7SourceBlock86KeysPart4Item1 (case7BoolAndTrue case7SourceBlock86KeysPart4Item2 (case7BoolAndTrue case7SourceBlock86KeysPart4Item3 rfl))))

theorem case7SourceBlock86RowsPart5Item0 : case7RowOk ((86,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock86KeysPart5Item0 : decide (((86,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock86RowsPart5Item1 : case7RowOk ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock86KeysPart5Item1 : decide (((86,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock86RowsPart5Item2 : case7RowOk ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock86KeysPart5Item2 : decide (((86,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock86RowsPart5Item3 : case7RowOk ((86,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock86RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock86KeysPart5Item3 : decide (((86,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock86RowsPart5 : case7RowsForBlock86Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock86Part5, List.all_cons, List.all_nil, case7SourceBlock86RowsPart5Item0, case7SourceBlock86RowsPart5Item1, case7SourceBlock86RowsPart5Item2, case7SourceBlock86RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock86KeysPart5 :
    case7RowsForBlock86Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock86KeysPart5Item0 (case7BoolAndTrue case7SourceBlock86KeysPart5Item1 (case7BoolAndTrue case7SourceBlock86KeysPart5Item2 (case7BoolAndTrue case7SourceBlock86KeysPart5Item3 rfl))))

private theorem case7SourceBlock86RowsPart6Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 86) case7BEntry246.2)) = true := by decide +kernel

theorem case7SourceBlock86RowsPart6Item0 : case7RowOk ((86,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock86RowsPart6Item0_batch).1)
theorem case7SourceBlock86KeysPart6Item0 : decide (((86,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock86RowsPart6Item1 : case7RowOk ((86,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((86,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock86RowsPart6Item0_batch).2)
theorem case7SourceBlock86KeysPart6Item1 : decide (((86,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((86,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock86RowsPart6 : case7RowsForBlock86Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock86Part6, List.all_cons, List.all_nil, case7SourceBlock86RowsPart6Item0, case7SourceBlock86RowsPart6Item1, Bool.true_and]

theorem case7SourceBlock86KeysPart6 :
    case7RowsForBlock86Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((86,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock86KeysPart6Item0 (case7BoolAndTrue case7SourceBlock86KeysPart6Item1 rfl))

theorem case7SourceBlock86Rows :
    case7RangeCheck case7ActualBlockRowsOK 86 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock86.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock86 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock86RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock86RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock86RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock86RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock86RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock86RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock86RowsPart0 p hp

theorem case7SourceBlock86Keys :
    case7RangeCheck case7ActualBlockKeysOK 86 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock86.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock86 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock86KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock86KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock86KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock86KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock86KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock86KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock86KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
