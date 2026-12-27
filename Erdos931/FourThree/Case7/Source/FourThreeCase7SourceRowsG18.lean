module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock73Enum :
    case7RangeCheck case7RowBlockCheck 73 1 = true :=
  case7BoundedRows_check 73 (by decide +kernel)

private theorem case7SourceBlock73RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry167.2)))) = true := by decide +kernel

theorem case7SourceBlock73RowsPart0Item0 : case7RowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock73KeysPart0Item0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock73RowsPart0Item1 : case7RowOk ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock73KeysPart0Item1 : decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock73RowsPart0Item2 : case7RowOk ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock73KeysPart0Item2 : decide (((73,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock73RowsPart0Item3 : case7RowOk ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock73KeysPart0Item3 : decide (((73,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock73RowsPart0 : case7RowsForBlock73Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part0, List.all_cons, List.all_nil, case7SourceBlock73RowsPart0Item0, case7SourceBlock73RowsPart0Item1, case7SourceBlock73RowsPart0Item2, case7SourceBlock73RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart0 :
    case7RowsForBlock73Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart0Item0 (case7BoolAndTrue case7SourceBlock73KeysPart0Item1 (case7BoolAndTrue case7SourceBlock73KeysPart0Item2 (case7BoolAndTrue case7SourceBlock73KeysPart0Item3 rfl))))

theorem case7SourceBlock73RowsPart1Item0 : case7RowOk ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock73KeysPart1Item0 : decide (((73,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock73RowsPart1Item1 : case7RowOk ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock73KeysPart1Item1 : decide (((73,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock73RowsPart1Item2 : case7RowOk ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock73KeysPart1Item2 : decide (((73,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock73RowsPart1Item3 : case7RowOk ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock73KeysPart1Item3 : decide (((73,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167 (by decide))

theorem case7SourceBlock73RowsPart1 : case7RowsForBlock73Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part1, List.all_cons, List.all_nil, case7SourceBlock73RowsPart1Item0, case7SourceBlock73RowsPart1Item1, case7SourceBlock73RowsPart1Item2, case7SourceBlock73RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart1 :
    case7RowsForBlock73Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart1Item0 (case7BoolAndTrue case7SourceBlock73KeysPart1Item1 (case7BoolAndTrue case7SourceBlock73KeysPart1Item2 (case7BoolAndTrue case7SourceBlock73KeysPart1Item3 rfl))))

private theorem case7SourceBlock73RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry168.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry171.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry173.2))) && (((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry174.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry175.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry176.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry177.2)))) = true := by decide +kernel

theorem case7SourceBlock73RowsPart2Item0 : case7RowOk ((73,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock73KeysPart2Item0 : decide (((73,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168 (by decide))

theorem case7SourceBlock73RowsPart2Item1 : case7RowOk ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock73KeysPart2Item1 : decide (((73,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock73RowsPart2Item2 : case7RowOk ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock73KeysPart2Item2 : decide (((73,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock73RowsPart2Item3 : case7RowOk ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock73KeysPart2Item3 : decide (((73,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock73RowsPart2 : case7RowsForBlock73Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part2, List.all_cons, List.all_nil, case7SourceBlock73RowsPart2Item0, case7SourceBlock73RowsPart2Item1, case7SourceBlock73RowsPart2Item2, case7SourceBlock73RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart2 :
    case7RowsForBlock73Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart2Item0 (case7BoolAndTrue case7SourceBlock73KeysPart2Item1 (case7BoolAndTrue case7SourceBlock73KeysPart2Item2 (case7BoolAndTrue case7SourceBlock73KeysPart2Item3 rfl))))

theorem case7SourceBlock73RowsPart3Item0 : case7RowOk ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock73KeysPart3Item0 : decide (((73,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock73RowsPart3Item1 : case7RowOk ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock73KeysPart3Item1 : decide (((73,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock73RowsPart3Item2 : case7RowOk ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock73KeysPart3Item2 : decide (((73,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176 (by decide))

theorem case7SourceBlock73RowsPart3Item3 : case7RowOk ((73,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock73KeysPart3Item3 : decide (((73,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177 (by decide))

theorem case7SourceBlock73RowsPart3 : case7RowsForBlock73Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part3, List.all_cons, List.all_nil, case7SourceBlock73RowsPart3Item0, case7SourceBlock73RowsPart3Item1, case7SourceBlock73RowsPart3Item2, case7SourceBlock73RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart3 :
    case7RowsForBlock73Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart3Item0 (case7BoolAndTrue case7SourceBlock73KeysPart3Item1 (case7BoolAndTrue case7SourceBlock73KeysPart3Item2 (case7BoolAndTrue case7SourceBlock73KeysPart3Item3 rfl))))

private theorem case7SourceBlock73RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry181.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry183.2))) && (((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry184.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry187.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry188.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry189.2)))) = true := by decide +kernel

theorem case7SourceBlock73RowsPart4Item0 : case7RowOk ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock73KeysPart4Item0 : decide (((73,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock73RowsPart4Item1 : case7RowOk ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock73KeysPart4Item1 : decide (((73,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock73RowsPart4Item2 : case7RowOk ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock73KeysPart4Item2 : decide (((73,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock73RowsPart4Item3 : case7RowOk ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock73KeysPart4Item3 : decide (((73,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183 (by decide))

theorem case7SourceBlock73RowsPart4 : case7RowsForBlock73Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part4, List.all_cons, List.all_nil, case7SourceBlock73RowsPart4Item0, case7SourceBlock73RowsPart4Item1, case7SourceBlock73RowsPart4Item2, case7SourceBlock73RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart4 :
    case7RowsForBlock73Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart4Item0 (case7BoolAndTrue case7SourceBlock73KeysPart4Item1 (case7BoolAndTrue case7SourceBlock73KeysPart4Item2 (case7BoolAndTrue case7SourceBlock73KeysPart4Item3 rfl))))

theorem case7SourceBlock73RowsPart5Item0 : case7RowOk ((73,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock73KeysPart5Item0 : decide (((73,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184 (by decide))

theorem case7SourceBlock73RowsPart5Item1 : case7RowOk ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock73KeysPart5Item1 : decide (((73,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock73RowsPart5Item2 : case7RowOk ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock73KeysPart5Item2 : decide (((73,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188 (by decide))

theorem case7SourceBlock73RowsPart5Item3 : case7RowOk ((73,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock73KeysPart5Item3 : decide (((73,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189 (by decide))

theorem case7SourceBlock73RowsPart5 : case7RowsForBlock73Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part5, List.all_cons, List.all_nil, case7SourceBlock73RowsPart5Item0, case7SourceBlock73RowsPart5Item1, case7SourceBlock73RowsPart5Item2, case7SourceBlock73RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart5 :
    case7RowsForBlock73Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart5Item0 (case7BoolAndTrue case7SourceBlock73KeysPart5Item1 (case7BoolAndTrue case7SourceBlock73KeysPart5Item2 (case7BoolAndTrue case7SourceBlock73KeysPart5Item3 rfl))))

private theorem case7SourceBlock73RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry192.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry196.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry197.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry198.2))) && (((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry203.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry216.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry217.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry218.2)))) = true := by decide +kernel

theorem case7SourceBlock73RowsPart6Item0 : case7RowOk ((73,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock73KeysPart6Item0 : decide (((73,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192 (by decide))

theorem case7SourceBlock73RowsPart6Item1 : case7RowOk ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock73KeysPart6Item1 : decide (((73,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock73RowsPart6Item2 : case7RowOk ((73,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock73KeysPart6Item2 : decide (((73,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock73RowsPart6Item3 : case7RowOk ((73,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock73KeysPart6Item3 : decide (((73,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198 (by decide))

theorem case7SourceBlock73RowsPart6 : case7RowsForBlock73Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part6, List.all_cons, List.all_nil, case7SourceBlock73RowsPart6Item0, case7SourceBlock73RowsPart6Item1, case7SourceBlock73RowsPart6Item2, case7SourceBlock73RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart6 :
    case7RowsForBlock73Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart6Item0 (case7BoolAndTrue case7SourceBlock73KeysPart6Item1 (case7BoolAndTrue case7SourceBlock73KeysPart6Item2 (case7BoolAndTrue case7SourceBlock73KeysPart6Item3 rfl))))

theorem case7SourceBlock73RowsPart7Item0 : case7RowOk ((73,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock73KeysPart7Item0 : decide (((73,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203 (by decide))

theorem case7SourceBlock73RowsPart7Item1 : case7RowOk ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock73KeysPart7Item1 : decide (((73,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216 (by decide))

theorem case7SourceBlock73RowsPart7Item2 : case7RowOk ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry217 case7BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock73KeysPart7Item2 : decide (((73,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry217 case7BEntryMem217 (by decide))

theorem case7SourceBlock73RowsPart7Item3 : case7RowOk ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry218 case7BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock73KeysPart7Item3 : decide (((73,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry218 case7BEntryMem218 (by decide))

theorem case7SourceBlock73RowsPart7 : case7RowsForBlock73Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part7, List.all_cons, List.all_nil, case7SourceBlock73RowsPart7Item0, case7SourceBlock73RowsPart7Item1, case7SourceBlock73RowsPart7Item2, case7SourceBlock73RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart7 :
    case7RowsForBlock73Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart7Item0 (case7BoolAndTrue case7SourceBlock73KeysPart7Item1 (case7BoolAndTrue case7SourceBlock73KeysPart7Item2 (case7BoolAndTrue case7SourceBlock73KeysPart7Item3 rfl))))

private theorem case7SourceBlock73RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry221.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry231.2)))) = true := by decide +kernel

theorem case7SourceBlock73RowsPart8Item0 : case7RowOk ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry221 case7BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock73KeysPart8Item0 : decide (((73,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry221 case7BEntryMem221 (by decide))

theorem case7SourceBlock73RowsPart8Item1 : case7RowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock73KeysPart8Item1 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock73RowsPart8Item2 : case7RowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock73KeysPart8Item2 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock73RowsPart8Item3 : case7RowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock73KeysPart8Item3 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock73RowsPart8 : case7RowsForBlock73Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part8, List.all_cons, List.all_nil, case7SourceBlock73RowsPart8Item0, case7SourceBlock73RowsPart8Item1, case7SourceBlock73RowsPart8Item2, case7SourceBlock73RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart8 :
    case7RowsForBlock73Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart8Item0 (case7BoolAndTrue case7SourceBlock73KeysPart8Item1 (case7BoolAndTrue case7SourceBlock73KeysPart8Item2 (case7BoolAndTrue case7SourceBlock73KeysPart8Item3 rfl))))

theorem case7SourceBlock73RowsPart9Item0 : case7RowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock73KeysPart9Item0 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock73RowsPart9Item1 : case7RowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock73KeysPart9Item1 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock73RowsPart9Item2 : case7RowOk ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock73KeysPart9Item2 : decide (((73,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock73RowsPart9Item3 : case7RowOk ((73,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock73KeysPart9Item3 : decide (((73,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock73RowsPart9 : case7RowsForBlock73Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part9, List.all_cons, List.all_nil, case7SourceBlock73RowsPart9Item0, case7SourceBlock73RowsPart9Item1, case7SourceBlock73RowsPart9Item2, case7SourceBlock73RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart9 :
    case7RowsForBlock73Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart9Item0 (case7BoolAndTrue case7SourceBlock73KeysPart9Item1 (case7BoolAndTrue case7SourceBlock73KeysPart9Item2 (case7BoolAndTrue case7SourceBlock73KeysPart9Item3 rfl))))

private theorem case7SourceBlock73RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry242.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry234.2))) && (((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry236.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry243.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry237.2)))) = true := by decide +kernel

theorem case7SourceBlock73RowsPart10Item0 : case7RowOk ((73,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock73KeysPart10Item0 : decide (((73,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock73RowsPart10Item1 : case7RowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock73KeysPart10Item1 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock73RowsPart10Item2 : case7RowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock73KeysPart10Item2 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock73RowsPart10Item3 : case7RowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock73KeysPart10Item3 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock73RowsPart10 : case7RowsForBlock73Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part10, List.all_cons, List.all_nil, case7SourceBlock73RowsPart10Item0, case7SourceBlock73RowsPart10Item1, case7SourceBlock73RowsPart10Item2, case7SourceBlock73RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart10 :
    case7RowsForBlock73Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart10Item0 (case7BoolAndTrue case7SourceBlock73KeysPart10Item1 (case7BoolAndTrue case7SourceBlock73KeysPart10Item2 (case7BoolAndTrue case7SourceBlock73KeysPart10Item3 rfl))))

theorem case7SourceBlock73RowsPart11Item0 : case7RowOk ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock73KeysPart11Item0 : decide (((73,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock73RowsPart11Item1 : case7RowOk ((73,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock73KeysPart11Item1 : decide (((73,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock73RowsPart11Item2 : case7RowOk ((73,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock73KeysPart11Item2 : decide (((73,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock73RowsPart11Item3 : case7RowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock73KeysPart11Item3 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock73RowsPart11 : case7RowsForBlock73Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part11, List.all_cons, List.all_nil, case7SourceBlock73RowsPart11Item0, case7SourceBlock73RowsPart11Item1, case7SourceBlock73RowsPart11Item2, case7SourceBlock73RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart11 :
    case7RowsForBlock73Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart11Item0 (case7BoolAndTrue case7SourceBlock73KeysPart11Item1 (case7BoolAndTrue case7SourceBlock73KeysPart11Item2 (case7BoolAndTrue case7SourceBlock73KeysPart11Item3 rfl))))

private theorem case7SourceBlock73RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry238.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry239.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry244.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry240.2))) && (((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry245.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry246.2)) && ((sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry241.2) && (sparseRow (case7LookupBlock case7BlockCache 73) case7BEntry247.2)))) = true := by decide +kernel

theorem case7SourceBlock73RowsPart12Item0 : case7RowOk ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock73KeysPart12Item0 : decide (((73,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock73RowsPart12Item1 : case7RowOk ((73,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock73KeysPart12Item1 : decide (((73,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock73RowsPart12Item2 : case7RowOk ((73,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock73KeysPart12Item2 : decide (((73,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock73RowsPart12Item3 : case7RowOk ((73,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock73KeysPart12Item3 : decide (((73,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock73RowsPart12 : case7RowsForBlock73Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part12, List.all_cons, List.all_nil, case7SourceBlock73RowsPart12Item0, case7SourceBlock73RowsPart12Item1, case7SourceBlock73RowsPart12Item2, case7SourceBlock73RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart12 :
    case7RowsForBlock73Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart12Item0 (case7BoolAndTrue case7SourceBlock73KeysPart12Item1 (case7BoolAndTrue case7SourceBlock73KeysPart12Item2 (case7BoolAndTrue case7SourceBlock73KeysPart12Item3 rfl))))

theorem case7SourceBlock73RowsPart13Item0 : case7RowOk ((73,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock73KeysPart13Item0 : decide (((73,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock73RowsPart13Item1 : case7RowOk ((73,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock73KeysPart13Item1 : decide (((73,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock73RowsPart13Item2 : case7RowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock73KeysPart13Item2 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock73RowsPart13Item3 : case7RowOk ((73,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((73,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock73RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock73KeysPart13Item3 : decide (((73,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((73,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247 (by decide))

theorem case7SourceBlock73RowsPart13 : case7RowsForBlock73Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock73Part13, List.all_cons, List.all_nil, case7SourceBlock73RowsPart13Item0, case7SourceBlock73RowsPart13Item1, case7SourceBlock73RowsPart13Item2, case7SourceBlock73RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock73KeysPart13 :
    case7RowsForBlock73Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((73,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock73KeysPart13Item0 (case7BoolAndTrue case7SourceBlock73KeysPart13Item1 (case7BoolAndTrue case7SourceBlock73KeysPart13Item2 (case7BoolAndTrue case7SourceBlock73KeysPart13Item3 rfl))))

theorem case7SourceBlock73Rows :
    case7RangeCheck case7ActualBlockRowsOK 73 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock73.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock73 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock73RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock73RowsPart0 p hp

theorem case7SourceBlock73Keys :
    case7RangeCheck case7ActualBlockKeysOK 73 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock73.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock73 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock73KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock73KeysPart0 p hp


theorem case7SourceBlock74Enum :
    case7RangeCheck case7RowBlockCheck 74 1 = true :=
  case7BoundedRows_check 74 (by decide +kernel)

private theorem case7SourceBlock74RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry171.2)))) = true := by decide +kernel

theorem case7SourceBlock74RowsPart0Item0 : case7RowOk ((74,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock74KeysPart0Item0 : decide (((74,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock74RowsPart0Item1 : case7RowOk ((74,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock74KeysPart0Item1 : decide (((74,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock74RowsPart0Item2 : case7RowOk ((74,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock74KeysPart0Item2 : decide (((74,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock74RowsPart0Item3 : case7RowOk ((74,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock74KeysPart0Item3 : decide (((74,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock74RowsPart0 : case7RowsForBlock74Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part0, List.all_cons, List.all_nil, case7SourceBlock74RowsPart0Item0, case7SourceBlock74RowsPart0Item1, case7SourceBlock74RowsPart0Item2, case7SourceBlock74RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart0 :
    case7RowsForBlock74Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart0Item0 (case7BoolAndTrue case7SourceBlock74KeysPart0Item1 (case7BoolAndTrue case7SourceBlock74KeysPart0Item2 (case7BoolAndTrue case7SourceBlock74KeysPart0Item3 rfl))))

theorem case7SourceBlock74RowsPart1Item0 : case7RowOk ((74,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock74KeysPart1Item0 : decide (((74,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock74RowsPart1Item1 : case7RowOk ((74,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock74KeysPart1Item1 : decide (((74,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock74RowsPart1Item2 : case7RowOk ((74,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock74KeysPart1Item2 : decide (((74,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock74RowsPart1Item3 : case7RowOk ((74,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock74KeysPart1Item3 : decide (((74,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock74RowsPart1 : case7RowsForBlock74Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part1, List.all_cons, List.all_nil, case7SourceBlock74RowsPart1Item0, case7SourceBlock74RowsPart1Item1, case7SourceBlock74RowsPart1Item2, case7SourceBlock74RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart1 :
    case7RowsForBlock74Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart1Item0 (case7BoolAndTrue case7SourceBlock74KeysPart1Item1 (case7BoolAndTrue case7SourceBlock74KeysPart1Item2 (case7BoolAndTrue case7SourceBlock74KeysPart1Item3 rfl))))

private theorem case7SourceBlock74RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry173.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry174.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry175.2))) && (((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry181.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry187.2)))) = true := by decide +kernel

theorem case7SourceBlock74RowsPart2Item0 : case7RowOk ((74,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock74KeysPart2Item0 : decide (((74,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock74RowsPart2Item1 : case7RowOk ((74,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock74KeysPart2Item1 : decide (((74,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock74RowsPart2Item2 : case7RowOk ((74,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock74KeysPart2Item2 : decide (((74,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock74RowsPart2Item3 : case7RowOk ((74,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock74KeysPart2Item3 : decide (((74,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock74RowsPart2 : case7RowsForBlock74Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part2, List.all_cons, List.all_nil, case7SourceBlock74RowsPart2Item0, case7SourceBlock74RowsPart2Item1, case7SourceBlock74RowsPart2Item2, case7SourceBlock74RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart2 :
    case7RowsForBlock74Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart2Item0 (case7BoolAndTrue case7SourceBlock74KeysPart2Item1 (case7BoolAndTrue case7SourceBlock74KeysPart2Item2 (case7BoolAndTrue case7SourceBlock74KeysPart2Item3 rfl))))

theorem case7SourceBlock74RowsPart3Item0 : case7RowOk ((74,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock74KeysPart3Item0 : decide (((74,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock74RowsPart3Item1 : case7RowOk ((74,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock74KeysPart3Item1 : decide (((74,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock74RowsPart3Item2 : case7RowOk ((74,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock74KeysPart3Item2 : decide (((74,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock74RowsPart3Item3 : case7RowOk ((74,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock74KeysPart3Item3 : decide (((74,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock74RowsPart3 : case7RowsForBlock74Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part3, List.all_cons, List.all_nil, case7SourceBlock74RowsPart3Item0, case7SourceBlock74RowsPart3Item1, case7SourceBlock74RowsPart3Item2, case7SourceBlock74RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart3 :
    case7RowsForBlock74Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart3Item0 (case7BoolAndTrue case7SourceBlock74KeysPart3Item1 (case7BoolAndTrue case7SourceBlock74KeysPart3Item2 (case7BoolAndTrue case7SourceBlock74KeysPart3Item3 rfl))))

private theorem case7SourceBlock74RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry216.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry231.2)))) = true := by decide +kernel

theorem case7SourceBlock74RowsPart4Item0 : case7RowOk ((74,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock74KeysPart4Item0 : decide (((74,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216 (by decide))

theorem case7SourceBlock74RowsPart4Item1 : case7RowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock74KeysPart4Item1 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock74RowsPart4Item2 : case7RowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock74KeysPart4Item2 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock74RowsPart4Item3 : case7RowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock74KeysPart4Item3 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock74RowsPart4 : case7RowsForBlock74Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part4, List.all_cons, List.all_nil, case7SourceBlock74RowsPart4Item0, case7SourceBlock74RowsPart4Item1, case7SourceBlock74RowsPart4Item2, case7SourceBlock74RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart4 :
    case7RowsForBlock74Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart4Item0 (case7BoolAndTrue case7SourceBlock74KeysPart4Item1 (case7BoolAndTrue case7SourceBlock74KeysPart4Item2 (case7BoolAndTrue case7SourceBlock74KeysPart4Item3 rfl))))

theorem case7SourceBlock74RowsPart5Item0 : case7RowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock74KeysPart5Item0 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock74RowsPart5Item1 : case7RowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock74KeysPart5Item1 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock74RowsPart5Item2 : case7RowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock74KeysPart5Item2 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock74RowsPart5Item3 : case7RowOk ((74,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock74KeysPart5Item3 : decide (((74,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock74RowsPart5 : case7RowsForBlock74Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part5, List.all_cons, List.all_nil, case7SourceBlock74RowsPart5Item0, case7SourceBlock74RowsPart5Item1, case7SourceBlock74RowsPart5Item2, case7SourceBlock74RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart5 :
    case7RowsForBlock74Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart5Item0 (case7BoolAndTrue case7SourceBlock74KeysPart5Item1 (case7BoolAndTrue case7SourceBlock74KeysPart5Item2 (case7BoolAndTrue case7SourceBlock74KeysPart5Item3 rfl))))

private theorem case7SourceBlock74RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry242.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry248.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry233.2))) && (((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry235.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry243.2)))) = true := by decide +kernel

theorem case7SourceBlock74RowsPart6Item0 : case7RowOk ((74,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock74KeysPart6Item0 : decide (((74,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock74RowsPart6Item1 : case7RowOk ((74,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock74KeysPart6Item1 : decide (((74,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248 (by decide))

theorem case7SourceBlock74RowsPart6Item2 : case7RowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock74KeysPart6Item2 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock74RowsPart6Item3 : case7RowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock74KeysPart6Item3 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock74RowsPart6 : case7RowsForBlock74Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part6, List.all_cons, List.all_nil, case7SourceBlock74RowsPart6Item0, case7SourceBlock74RowsPart6Item1, case7SourceBlock74RowsPart6Item2, case7SourceBlock74RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart6 :
    case7RowsForBlock74Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart6Item0 (case7BoolAndTrue case7SourceBlock74KeysPart6Item1 (case7BoolAndTrue case7SourceBlock74KeysPart6Item2 (case7BoolAndTrue case7SourceBlock74KeysPart6Item3 rfl))))

theorem case7SourceBlock74RowsPart7Item0 : case7RowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock74KeysPart7Item0 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock74RowsPart7Item1 : case7RowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock74KeysPart7Item1 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock74RowsPart7Item2 : case7RowOk ((74,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock74KeysPart7Item2 : decide (((74,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock74RowsPart7Item3 : case7RowOk ((74,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock74KeysPart7Item3 : decide (((74,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock74RowsPart7 : case7RowsForBlock74Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part7, List.all_cons, List.all_nil, case7SourceBlock74RowsPart7Item0, case7SourceBlock74RowsPart7Item1, case7SourceBlock74RowsPart7Item2, case7SourceBlock74RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart7 :
    case7RowsForBlock74Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart7Item0 (case7BoolAndTrue case7SourceBlock74KeysPart7Item1 (case7BoolAndTrue case7SourceBlock74KeysPart7Item2 (case7BoolAndTrue case7SourceBlock74KeysPart7Item3 rfl))))

private theorem case7SourceBlock74RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry249.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry237.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry238.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry239.2))) && (((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry244.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry250.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry245.2)))) = true := by decide +kernel

theorem case7SourceBlock74RowsPart8Item0 : case7RowOk ((74,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock74KeysPart8Item0 : decide (((74,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249 (by decide))

theorem case7SourceBlock74RowsPart8Item1 : case7RowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock74KeysPart8Item1 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock74RowsPart8Item2 : case7RowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock74KeysPart8Item2 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock74RowsPart8Item3 : case7RowOk ((74,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock74KeysPart8Item3 : decide (((74,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock74RowsPart8 : case7RowsForBlock74Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part8, List.all_cons, List.all_nil, case7SourceBlock74RowsPart8Item0, case7SourceBlock74RowsPart8Item1, case7SourceBlock74RowsPart8Item2, case7SourceBlock74RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart8 :
    case7RowsForBlock74Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart8Item0 (case7BoolAndTrue case7SourceBlock74KeysPart8Item1 (case7BoolAndTrue case7SourceBlock74KeysPart8Item2 (case7BoolAndTrue case7SourceBlock74KeysPart8Item3 rfl))))

theorem case7SourceBlock74RowsPart9Item0 : case7RowOk ((74,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock74KeysPart9Item0 : decide (((74,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock74RowsPart9Item1 : case7RowOk ((74,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock74KeysPart9Item1 : decide (((74,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250 (by decide))

theorem case7SourceBlock74RowsPart9Item2 : case7RowOk ((74,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock74KeysPart9Item2 : decide (((74,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock74RowsPart9Item3 : case7RowOk ((74,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock74KeysPart9Item3 : decide (((74,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock74RowsPart9 : case7RowsForBlock74Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part9, List.all_cons, List.all_nil, case7SourceBlock74RowsPart9Item0, case7SourceBlock74RowsPart9Item1, case7SourceBlock74RowsPart9Item2, case7SourceBlock74RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart9 :
    case7RowsForBlock74Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart9Item0 (case7BoolAndTrue case7SourceBlock74KeysPart9Item1 (case7BoolAndTrue case7SourceBlock74KeysPart9Item2 (case7BoolAndTrue case7SourceBlock74KeysPart9Item3 rfl))))

private theorem case7SourceBlock74RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry251.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry252.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry246.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry253.2))) && (((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry254.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry255.2)) && ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry241.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry247.2)))) = true := by decide +kernel

theorem case7SourceBlock74RowsPart10Item0 : case7RowOk ((74,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock74KeysPart10Item0 : decide (((74,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251 (by decide))

theorem case7SourceBlock74RowsPart10Item1 : case7RowOk ((74,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock74KeysPart10Item1 : decide (((74,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252 (by decide))

theorem case7SourceBlock74RowsPart10Item2 : case7RowOk ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock74KeysPart10Item2 : decide (((74,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock74RowsPart10Item3 : case7RowOk ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock74KeysPart10Item3 : decide (((74,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock74RowsPart10 : case7RowsForBlock74Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part10, List.all_cons, List.all_nil, case7SourceBlock74RowsPart10Item0, case7SourceBlock74RowsPart10Item1, case7SourceBlock74RowsPart10Item2, case7SourceBlock74RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart10 :
    case7RowsForBlock74Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart10Item0 (case7BoolAndTrue case7SourceBlock74KeysPart10Item1 (case7BoolAndTrue case7SourceBlock74KeysPart10Item2 (case7BoolAndTrue case7SourceBlock74KeysPart10Item3 rfl))))

theorem case7SourceBlock74RowsPart11Item0 : case7RowOk ((74,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock74KeysPart11Item0 : decide (((74,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock74RowsPart11Item1 : case7RowOk ((74,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock74KeysPart11Item1 : decide (((74,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock74RowsPart11Item2 : case7RowOk ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock74KeysPart11Item2 : decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock74RowsPart11Item3 : case7RowOk ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock74RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock74KeysPart11Item3 : decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247 (by decide))

theorem case7SourceBlock74RowsPart11 : case7RowsForBlock74Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part11, List.all_cons, List.all_nil, case7SourceBlock74RowsPart11Item0, case7SourceBlock74RowsPart11Item1, case7SourceBlock74RowsPart11Item2, case7SourceBlock74RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock74KeysPart11 :
    case7RowsForBlock74Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart11Item0 (case7BoolAndTrue case7SourceBlock74KeysPart11Item1 (case7BoolAndTrue case7SourceBlock74KeysPart11Item2 (case7BoolAndTrue case7SourceBlock74KeysPart11Item3 rfl))))

private theorem case7SourceBlock74RowsPart12Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry256.2) && (sparseRow (case7LookupBlock case7BlockCache 74) case7BEntry257.2)) = true := by decide +kernel

theorem case7SourceBlock74RowsPart12Item0 : case7RowOk ((74,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry256 case7BEntryMem256
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock74RowsPart12Item0_batch).1)
theorem case7SourceBlock74KeysPart12Item0 : decide (((74,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry256 case7BEntryMem256 (by decide))

theorem case7SourceBlock74RowsPart12Item1 : case7RowOk ((74,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((74,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry257 case7BEntryMem257
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock74RowsPart12Item0_batch).2)
theorem case7SourceBlock74KeysPart12Item1 : decide (((74,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((74,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry257 case7BEntryMem257 (by decide))

theorem case7SourceBlock74RowsPart12 : case7RowsForBlock74Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock74Part12, List.all_cons, List.all_nil, case7SourceBlock74RowsPart12Item0, case7SourceBlock74RowsPart12Item1, Bool.true_and]

theorem case7SourceBlock74KeysPart12 :
    case7RowsForBlock74Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock74KeysPart12Item0 (case7BoolAndTrue case7SourceBlock74KeysPart12Item1 rfl))

theorem case7SourceBlock74Rows :
    case7RangeCheck case7ActualBlockRowsOK 74 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock74.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock74 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock74RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock74RowsPart0 p hp

theorem case7SourceBlock74Keys :
    case7RangeCheck case7ActualBlockKeysOK 74 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock74.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock74 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock74KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock74KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
