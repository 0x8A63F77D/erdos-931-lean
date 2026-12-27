module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock78Enum :
    case7RangeCheck case7RowBlockCheck 78 1 = true :=
  case7BoundedRows_check 78 (by decide +kernel)

private theorem case7SourceBlock78RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry167.2)))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart0Item0 : case7RowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock78KeysPart0Item0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock78RowsPart0Item1 : case7RowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock78KeysPart0Item1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock78RowsPart0Item2 : case7RowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock78KeysPart0Item2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock78RowsPart0Item3 : case7RowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock78KeysPart0Item3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock78RowsPart0 : case7RowsForBlock78Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part0, List.all_cons, List.all_nil, case7SourceBlock78RowsPart0Item0, case7SourceBlock78RowsPart0Item1, case7SourceBlock78RowsPart0Item2, case7SourceBlock78RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart0 :
    case7RowsForBlock78Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart0Item0 (case7BoolAndTrue case7SourceBlock78KeysPart0Item1 (case7BoolAndTrue case7SourceBlock78KeysPart0Item2 (case7BoolAndTrue case7SourceBlock78KeysPart0Item3 rfl))))

theorem case7SourceBlock78RowsPart1Item0 : case7RowOk ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock78KeysPart1Item0 : decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock78RowsPart1Item1 : case7RowOk ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock78KeysPart1Item1 : decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock78RowsPart1Item2 : case7RowOk ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock78KeysPart1Item2 : decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock78RowsPart1Item3 : case7RowOk ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock78KeysPart1Item3 : decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167 (by decide))

theorem case7SourceBlock78RowsPart1 : case7RowsForBlock78Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part1, List.all_cons, List.all_nil, case7SourceBlock78RowsPart1Item0, case7SourceBlock78RowsPart1Item1, case7SourceBlock78RowsPart1Item2, case7SourceBlock78RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart1 :
    case7RowsForBlock78Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart1Item0 (case7BoolAndTrue case7SourceBlock78KeysPart1Item1 (case7BoolAndTrue case7SourceBlock78KeysPart1Item2 (case7BoolAndTrue case7SourceBlock78KeysPart1Item3 rfl))))

private theorem case7SourceBlock78RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry168.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry169.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry172.2))) && (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry173.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry174.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry175.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry176.2)))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart2Item0 : case7RowOk ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock78KeysPart2Item0 : decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168 (by decide))

theorem case7SourceBlock78RowsPart2Item1 : case7RowOk ((78,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry169 case7BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock78KeysPart2Item1 : decide (((78,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry169 case7BEntryMem169 (by decide))

theorem case7SourceBlock78RowsPart2Item2 : case7RowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock78KeysPart2Item2 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock78RowsPart2Item3 : case7RowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock78KeysPart2Item3 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock78RowsPart2 : case7RowsForBlock78Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part2, List.all_cons, List.all_nil, case7SourceBlock78RowsPart2Item0, case7SourceBlock78RowsPart2Item1, case7SourceBlock78RowsPart2Item2, case7SourceBlock78RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart2 :
    case7RowsForBlock78Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart2Item0 (case7BoolAndTrue case7SourceBlock78KeysPart2Item1 (case7BoolAndTrue case7SourceBlock78KeysPart2Item2 (case7BoolAndTrue case7SourceBlock78KeysPart2Item3 rfl))))

theorem case7SourceBlock78RowsPart3Item0 : case7RowOk ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock78KeysPart3Item0 : decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock78RowsPart3Item1 : case7RowOk ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock78KeysPart3Item1 : decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock78RowsPart3Item2 : case7RowOk ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock78KeysPart3Item2 : decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock78RowsPart3Item3 : case7RowOk ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock78KeysPart3Item3 : decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176 (by decide))

theorem case7SourceBlock78RowsPart3 : case7RowsForBlock78Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part3, List.all_cons, List.all_nil, case7SourceBlock78RowsPart3Item0, case7SourceBlock78RowsPart3Item1, case7SourceBlock78RowsPart3Item2, case7SourceBlock78RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart3 :
    case7RowsForBlock78Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart3Item0 (case7BoolAndTrue case7SourceBlock78KeysPart3Item1 (case7BoolAndTrue case7SourceBlock78KeysPart3Item2 (case7BoolAndTrue case7SourceBlock78KeysPart3Item3 rfl))))

private theorem case7SourceBlock78RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry177.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry178.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry181.2))) && (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry183.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry184.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry185.2)))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart4Item0 : case7RowOk ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock78KeysPart4Item0 : decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177 (by decide))

theorem case7SourceBlock78RowsPart4Item1 : case7RowOk ((78,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry178 case7BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock78KeysPart4Item1 : decide (((78,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry178 case7BEntryMem178 (by decide))

theorem case7SourceBlock78RowsPart4Item2 : case7RowOk ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock78KeysPart4Item2 : decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock78RowsPart4Item3 : case7RowOk ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock78KeysPart4Item3 : decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock78RowsPart4 : case7RowsForBlock78Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part4, List.all_cons, List.all_nil, case7SourceBlock78RowsPart4Item0, case7SourceBlock78RowsPart4Item1, case7SourceBlock78RowsPart4Item2, case7SourceBlock78RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart4 :
    case7RowsForBlock78Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart4Item0 (case7BoolAndTrue case7SourceBlock78KeysPart4Item1 (case7BoolAndTrue case7SourceBlock78KeysPart4Item2 (case7BoolAndTrue case7SourceBlock78KeysPart4Item3 rfl))))

theorem case7SourceBlock78RowsPart5Item0 : case7RowOk ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock78KeysPart5Item0 : decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock78RowsPart5Item1 : case7RowOk ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock78KeysPart5Item1 : decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183 (by decide))

theorem case7SourceBlock78RowsPart5Item2 : case7RowOk ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock78KeysPart5Item2 : decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184 (by decide))

theorem case7SourceBlock78RowsPart5Item3 : case7RowOk ((78,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry185 case7BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock78KeysPart5Item3 : decide (((78,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry185 case7BEntryMem185 (by decide))

theorem case7SourceBlock78RowsPart5 : case7RowsForBlock78Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part5, List.all_cons, List.all_nil, case7SourceBlock78RowsPart5Item0, case7SourceBlock78RowsPart5Item1, case7SourceBlock78RowsPart5Item2, case7SourceBlock78RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart5 :
    case7RowsForBlock78Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart5Item0 (case7BoolAndTrue case7SourceBlock78KeysPart5Item1 (case7BoolAndTrue case7SourceBlock78KeysPart5Item2 (case7BoolAndTrue case7SourceBlock78KeysPart5Item3 rfl))))

private theorem case7SourceBlock78RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry187.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry188.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry189.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry190.2))) && (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry192.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry193.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry197.2)))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart6Item0 : case7RowOk ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock78KeysPart6Item0 : decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock78RowsPart6Item1 : case7RowOk ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock78KeysPart6Item1 : decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188 (by decide))

theorem case7SourceBlock78RowsPart6Item2 : case7RowOk ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock78KeysPart6Item2 : decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189 (by decide))

theorem case7SourceBlock78RowsPart6Item3 : case7RowOk ((78,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry190 case7BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock78KeysPart6Item3 : decide (((78,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry190 case7BEntryMem190 (by decide))

theorem case7SourceBlock78RowsPart6 : case7RowsForBlock78Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part6, List.all_cons, List.all_nil, case7SourceBlock78RowsPart6Item0, case7SourceBlock78RowsPart6Item1, case7SourceBlock78RowsPart6Item2, case7SourceBlock78RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart6 :
    case7RowsForBlock78Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart6Item0 (case7BoolAndTrue case7SourceBlock78KeysPart6Item1 (case7BoolAndTrue case7SourceBlock78KeysPart6Item2 (case7BoolAndTrue case7SourceBlock78KeysPart6Item3 rfl))))

theorem case7SourceBlock78RowsPart7Item0 : case7RowOk ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock78KeysPart7Item0 : decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192 (by decide))

theorem case7SourceBlock78RowsPart7Item1 : case7RowOk ((78,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry193 case7BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock78KeysPart7Item1 : decide (((78,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry193 case7BEntryMem193 (by decide))

theorem case7SourceBlock78RowsPart7Item2 : case7RowOk ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock78KeysPart7Item2 : decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock78RowsPart7Item3 : case7RowOk ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock78KeysPart7Item3 : decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock78RowsPart7 : case7RowsForBlock78Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part7, List.all_cons, List.all_nil, case7SourceBlock78RowsPart7Item0, case7SourceBlock78RowsPart7Item1, case7SourceBlock78RowsPart7Item2, case7SourceBlock78RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart7 :
    case7RowsForBlock78Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart7Item0 (case7BoolAndTrue case7SourceBlock78KeysPart7Item1 (case7BoolAndTrue case7SourceBlock78KeysPart7Item2 (case7BoolAndTrue case7SourceBlock78KeysPart7Item3 rfl))))

private theorem case7SourceBlock78RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry198.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry199.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry200.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry201.2))) && (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry203.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry204.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry205.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry206.2)))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart8Item0 : case7RowOk ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock78KeysPart8Item0 : decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198 (by decide))

theorem case7SourceBlock78RowsPart8Item1 : case7RowOk ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock78KeysPart8Item1 : decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199 (by decide))

theorem case7SourceBlock78RowsPart8Item2 : case7RowOk ((78,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry200 case7BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock78KeysPart8Item2 : decide (((78,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry200 case7BEntryMem200 (by decide))

theorem case7SourceBlock78RowsPart8Item3 : case7RowOk ((78,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry201 case7BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock78KeysPart8Item3 : decide (((78,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry201 case7BEntryMem201 (by decide))

theorem case7SourceBlock78RowsPart8 : case7RowsForBlock78Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part8, List.all_cons, List.all_nil, case7SourceBlock78RowsPart8Item0, case7SourceBlock78RowsPart8Item1, case7SourceBlock78RowsPart8Item2, case7SourceBlock78RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart8 :
    case7RowsForBlock78Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart8Item0 (case7BoolAndTrue case7SourceBlock78KeysPart8Item1 (case7BoolAndTrue case7SourceBlock78KeysPart8Item2 (case7BoolAndTrue case7SourceBlock78KeysPart8Item3 rfl))))

theorem case7SourceBlock78RowsPart9Item0 : case7RowOk ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock78KeysPart9Item0 : decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203 (by decide))

theorem case7SourceBlock78RowsPart9Item1 : case7RowOk ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock78KeysPart9Item1 : decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204 (by decide))

theorem case7SourceBlock78RowsPart9Item2 : case7RowOk ((78,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry205 case7BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock78KeysPart9Item2 : decide (((78,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry205 case7BEntryMem205 (by decide))

theorem case7SourceBlock78RowsPart9Item3 : case7RowOk ((78,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry206 case7BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock78KeysPart9Item3 : decide (((78,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry206 case7BEntryMem206 (by decide))

theorem case7SourceBlock78RowsPart9 : case7RowsForBlock78Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part9, List.all_cons, List.all_nil, case7SourceBlock78RowsPart9Item0, case7SourceBlock78RowsPart9Item1, case7SourceBlock78RowsPart9Item2, case7SourceBlock78RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart9 :
    case7RowsForBlock78Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart9Item0 (case7BoolAndTrue case7SourceBlock78KeysPart9Item1 (case7BoolAndTrue case7SourceBlock78KeysPart9Item2 (case7BoolAndTrue case7SourceBlock78KeysPart9Item3 rfl))))

private theorem case7SourceBlock78RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry208.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry209.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry212.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry213.2))) && (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry216.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry217.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry218.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry221.2)))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart10Item0 : case7RowOk ((78,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry208 case7BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock78KeysPart10Item0 : decide (((78,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry208 case7BEntryMem208 (by decide))

theorem case7SourceBlock78RowsPart10Item1 : case7RowOk ((78,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry209 case7BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock78KeysPart10Item1 : decide (((78,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry209 case7BEntryMem209 (by decide))

theorem case7SourceBlock78RowsPart10Item2 : case7RowOk ((78,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry212 case7BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock78KeysPart10Item2 : decide (((78,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry212 case7BEntryMem212 (by decide))

theorem case7SourceBlock78RowsPart10Item3 : case7RowOk ((78,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry213 case7BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock78KeysPart10Item3 : decide (((78,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry213 case7BEntryMem213 (by decide))

theorem case7SourceBlock78RowsPart10 : case7RowsForBlock78Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part10, List.all_cons, List.all_nil, case7SourceBlock78RowsPart10Item0, case7SourceBlock78RowsPart10Item1, case7SourceBlock78RowsPart10Item2, case7SourceBlock78RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart10 :
    case7RowsForBlock78Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart10Item0 (case7BoolAndTrue case7SourceBlock78KeysPart10Item1 (case7BoolAndTrue case7SourceBlock78KeysPart10Item2 (case7BoolAndTrue case7SourceBlock78KeysPart10Item3 rfl))))

theorem case7SourceBlock78RowsPart11Item0 : case7RowOk ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock78KeysPart11Item0 : decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216 (by decide))

theorem case7SourceBlock78RowsPart11Item1 : case7RowOk ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry217 case7BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock78KeysPart11Item1 : decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry217 case7BEntryMem217 (by decide))

theorem case7SourceBlock78RowsPart11Item2 : case7RowOk ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry218 case7BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock78KeysPart11Item2 : decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry218 case7BEntryMem218 (by decide))

theorem case7SourceBlock78RowsPart11Item3 : case7RowOk ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry221 case7BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock78KeysPart11Item3 : decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry221 case7BEntryMem221 (by decide))

theorem case7SourceBlock78RowsPart11 : case7RowsForBlock78Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part11, List.all_cons, List.all_nil, case7SourceBlock78RowsPart11Item0, case7SourceBlock78RowsPart11Item1, case7SourceBlock78RowsPart11Item2, case7SourceBlock78RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart11 :
    case7RowsForBlock78Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart11Item0 (case7BoolAndTrue case7SourceBlock78KeysPart11Item1 (case7BoolAndTrue case7SourceBlock78KeysPart11Item2 (case7BoolAndTrue case7SourceBlock78KeysPart11Item3 rfl))))

private theorem case7SourceBlock78RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry228.2))) && (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry229.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry230.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart12Item0 : case7RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock78KeysPart12Item0 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock78RowsPart12Item1 : case7RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock78KeysPart12Item1 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock78RowsPart12Item2 : case7RowOk ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock78KeysPart12Item2 : decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock78RowsPart12Item3 : case7RowOk ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock78KeysPart12Item3 : decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock78RowsPart12 : case7RowsForBlock78Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part12, List.all_cons, List.all_nil, case7SourceBlock78RowsPart12Item0, case7SourceBlock78RowsPart12Item1, case7SourceBlock78RowsPart12Item2, case7SourceBlock78RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart12 :
    case7RowsForBlock78Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart12Item0 (case7BoolAndTrue case7SourceBlock78KeysPart12Item1 (case7BoolAndTrue case7SourceBlock78KeysPart12Item2 (case7BoolAndTrue case7SourceBlock78KeysPart12Item3 rfl))))

theorem case7SourceBlock78RowsPart13Item0 : case7RowOk ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock78KeysPart13Item0 : decide (((78,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock78RowsPart13Item1 : case7RowOk ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock78KeysPart13Item1 : decide (((78,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock78RowsPart13Item2 : case7RowOk ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock78KeysPart13Item2 : decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock78RowsPart13Item3 : case7RowOk ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock78KeysPart13Item3 : decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock78RowsPart13 : case7RowsForBlock78Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part13, List.all_cons, List.all_nil, case7SourceBlock78RowsPart13Item0, case7SourceBlock78RowsPart13Item1, case7SourceBlock78RowsPart13Item2, case7SourceBlock78RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart13 :
    case7RowsForBlock78Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart13Item0 (case7BoolAndTrue case7SourceBlock78KeysPart13Item1 (case7BoolAndTrue case7SourceBlock78KeysPart13Item2 (case7BoolAndTrue case7SourceBlock78KeysPart13Item3 rfl))))

private theorem case7SourceBlock78RowsPart14Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry235.2)) && ((sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 78) case7BEntry238.2))) = true := by decide +kernel

theorem case7SourceBlock78RowsPart14Item0 : case7RowOk ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart14Item0_batch).1).1)
theorem case7SourceBlock78KeysPart14Item0 : decide (((78,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock78RowsPart14Item1 : case7RowOk ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart14Item0_batch).1).2)
theorem case7SourceBlock78KeysPart14Item1 : decide (((78,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock78RowsPart14Item2 : case7RowOk ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart14Item0_batch).2).1)
theorem case7SourceBlock78KeysPart14Item2 : decide (((78,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock78RowsPart14Item3 : case7RowOk ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock78RowsPart14Item0_batch).2).2)
theorem case7SourceBlock78KeysPart14Item3 : decide (((78,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock78RowsPart14 : case7RowsForBlock78Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock78Part14, List.all_cons, List.all_nil, case7SourceBlock78RowsPart14Item0, case7SourceBlock78RowsPart14Item1, case7SourceBlock78RowsPart14Item2, case7SourceBlock78RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock78KeysPart14 :
    case7RowsForBlock78Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock78KeysPart14Item0 (case7BoolAndTrue case7SourceBlock78KeysPart14Item1 (case7BoolAndTrue case7SourceBlock78KeysPart14Item2 (case7BoolAndTrue case7SourceBlock78KeysPart14Item3 rfl))))

theorem case7SourceBlock78Rows :
    case7RangeCheck case7ActualBlockRowsOK 78 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock78.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock78RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock78RowsPart0 p hp

theorem case7SourceBlock78Keys :
    case7RangeCheck case7ActualBlockKeysOK 78 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock78.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock78KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock78KeysPart0 p hp


theorem case7SourceBlock79Enum :
    case7RangeCheck case7RowBlockCheck 79 1 = true :=
  case7BoundedRows_check 79 (by decide +kernel)

private theorem case7SourceBlock79RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry167.2)))) = true := by decide +kernel

theorem case7SourceBlock79RowsPart0Item0 : case7RowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock79KeysPart0Item0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock79RowsPart0Item1 : case7RowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock79KeysPart0Item1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock79RowsPart0Item2 : case7RowOk ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock79KeysPart0Item2 : decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock79RowsPart0Item3 : case7RowOk ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock79KeysPart0Item3 : decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock79RowsPart0 : case7RowsForBlock79Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part0, List.all_cons, List.all_nil, case7SourceBlock79RowsPart0Item0, case7SourceBlock79RowsPart0Item1, case7SourceBlock79RowsPart0Item2, case7SourceBlock79RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart0 :
    case7RowsForBlock79Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart0Item0 (case7BoolAndTrue case7SourceBlock79KeysPart0Item1 (case7BoolAndTrue case7SourceBlock79KeysPart0Item2 (case7BoolAndTrue case7SourceBlock79KeysPart0Item3 rfl))))

theorem case7SourceBlock79RowsPart1Item0 : case7RowOk ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock79KeysPart1Item0 : decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock79RowsPart1Item1 : case7RowOk ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock79KeysPart1Item1 : decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock79RowsPart1Item2 : case7RowOk ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock79KeysPart1Item2 : decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock79RowsPart1Item3 : case7RowOk ((79,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock79KeysPart1Item3 : decide (((79,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167 (by decide))

theorem case7SourceBlock79RowsPart1 : case7RowsForBlock79Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part1, List.all_cons, List.all_nil, case7SourceBlock79RowsPart1Item0, case7SourceBlock79RowsPart1Item1, case7SourceBlock79RowsPart1Item2, case7SourceBlock79RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart1 :
    case7RowsForBlock79Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart1Item0 (case7BoolAndTrue case7SourceBlock79KeysPart1Item1 (case7BoolAndTrue case7SourceBlock79KeysPart1Item2 (case7BoolAndTrue case7SourceBlock79KeysPart1Item3 rfl))))

private theorem case7SourceBlock79RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry171.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry172.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry173.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry174.2))) && (((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry175.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry176.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry181.2)))) = true := by decide +kernel

theorem case7SourceBlock79RowsPart2Item0 : case7RowOk ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock79KeysPart2Item0 : decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock79RowsPart2Item1 : case7RowOk ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock79KeysPart2Item1 : decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock79RowsPart2Item2 : case7RowOk ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock79KeysPart2Item2 : decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock79RowsPart2Item3 : case7RowOk ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock79KeysPart2Item3 : decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock79RowsPart2 : case7RowsForBlock79Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part2, List.all_cons, List.all_nil, case7SourceBlock79RowsPart2Item0, case7SourceBlock79RowsPart2Item1, case7SourceBlock79RowsPart2Item2, case7SourceBlock79RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart2 :
    case7RowsForBlock79Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart2Item0 (case7BoolAndTrue case7SourceBlock79KeysPart2Item1 (case7BoolAndTrue case7SourceBlock79KeysPart2Item2 (case7BoolAndTrue case7SourceBlock79KeysPart2Item3 rfl))))

theorem case7SourceBlock79RowsPart3Item0 : case7RowOk ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock79KeysPart3Item0 : decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock79RowsPart3Item1 : case7RowOk ((79,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock79KeysPart3Item1 : decide (((79,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176 (by decide))

theorem case7SourceBlock79RowsPart3Item2 : case7RowOk ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock79KeysPart3Item2 : decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock79RowsPart3Item3 : case7RowOk ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock79KeysPart3Item3 : decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock79RowsPart3 : case7RowsForBlock79Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part3, List.all_cons, List.all_nil, case7SourceBlock79RowsPart3Item0, case7SourceBlock79RowsPart3Item1, case7SourceBlock79RowsPart3Item2, case7SourceBlock79RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart3 :
    case7RowsForBlock79Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart3Item0 (case7BoolAndTrue case7SourceBlock79KeysPart3Item1 (case7BoolAndTrue case7SourceBlock79KeysPart3Item2 (case7BoolAndTrue case7SourceBlock79KeysPart3Item3 rfl))))

private theorem case7SourceBlock79RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry183.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry187.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry188.2))) && (((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry197.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry216.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry225.2)))) = true := by decide +kernel

theorem case7SourceBlock79RowsPart4Item0 : case7RowOk ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock79KeysPart4Item0 : decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock79RowsPart4Item1 : case7RowOk ((79,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock79KeysPart4Item1 : decide (((79,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183 (by decide))

theorem case7SourceBlock79RowsPart4Item2 : case7RowOk ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock79KeysPart4Item2 : decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock79RowsPart4Item3 : case7RowOk ((79,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock79KeysPart4Item3 : decide (((79,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188 (by decide))

theorem case7SourceBlock79RowsPart4 : case7RowsForBlock79Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part4, List.all_cons, List.all_nil, case7SourceBlock79RowsPart4Item0, case7SourceBlock79RowsPart4Item1, case7SourceBlock79RowsPart4Item2, case7SourceBlock79RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart4 :
    case7RowsForBlock79Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart4Item0 (case7BoolAndTrue case7SourceBlock79KeysPart4Item1 (case7BoolAndTrue case7SourceBlock79KeysPart4Item2 (case7BoolAndTrue case7SourceBlock79KeysPart4Item3 rfl))))

theorem case7SourceBlock79RowsPart5Item0 : case7RowOk ((79,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock79KeysPart5Item0 : decide (((79,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock79RowsPart5Item1 : case7RowOk ((79,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock79KeysPart5Item1 : decide (((79,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock79RowsPart5Item2 : case7RowOk ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock79KeysPart5Item2 : decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216 (by decide))

theorem case7SourceBlock79RowsPart5Item3 : case7RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock79KeysPart5Item3 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock79RowsPart5 : case7RowsForBlock79Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part5, List.all_cons, List.all_nil, case7SourceBlock79RowsPart5Item0, case7SourceBlock79RowsPart5Item1, case7SourceBlock79RowsPart5Item2, case7SourceBlock79RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart5 :
    case7RowsForBlock79Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart5Item0 (case7BoolAndTrue case7SourceBlock79KeysPart5Item1 (case7BoolAndTrue case7SourceBlock79KeysPart5Item2 (case7BoolAndTrue case7SourceBlock79KeysPart5Item3 rfl))))

private theorem case7SourceBlock79RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry227.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry229.2))) && (((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry231.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry233.2)))) = true := by decide +kernel

theorem case7SourceBlock79RowsPart6Item0 : case7RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock79KeysPart6Item0 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock79RowsPart6Item1 : case7RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock79KeysPart6Item1 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock79RowsPart6Item2 : case7RowOk ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock79KeysPart6Item2 : decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock79RowsPart6Item3 : case7RowOk ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock79KeysPart6Item3 : decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock79RowsPart6 : case7RowsForBlock79Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part6, List.all_cons, List.all_nil, case7SourceBlock79RowsPart6Item0, case7SourceBlock79RowsPart6Item1, case7SourceBlock79RowsPart6Item2, case7SourceBlock79RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart6 :
    case7RowsForBlock79Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart6Item0 (case7BoolAndTrue case7SourceBlock79KeysPart6Item1 (case7BoolAndTrue case7SourceBlock79KeysPart6Item2 (case7BoolAndTrue case7SourceBlock79KeysPart6Item3 rfl))))

theorem case7SourceBlock79RowsPart7Item0 : case7RowOk ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock79KeysPart7Item0 : decide (((79,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock79RowsPart7Item1 : case7RowOk ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock79KeysPart7Item1 : decide (((79,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock79RowsPart7Item2 : case7RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock79KeysPart7Item2 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock79RowsPart7Item3 : case7RowOk ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock79KeysPart7Item3 : decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock79RowsPart7 : case7RowsForBlock79Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part7, List.all_cons, List.all_nil, case7SourceBlock79RowsPart7Item0, case7SourceBlock79RowsPart7Item1, case7SourceBlock79RowsPart7Item2, case7SourceBlock79RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart7 :
    case7RowsForBlock79Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart7Item0 (case7BoolAndTrue case7SourceBlock79KeysPart7Item1 (case7BoolAndTrue case7SourceBlock79KeysPart7Item2 (case7BoolAndTrue case7SourceBlock79KeysPart7Item3 rfl))))

private theorem case7SourceBlock79RowsPart8Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry234.2) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry236.2))) && (((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry237.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry238.2)) && ((sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry239.2) && (sparseRow (case7LookupBlock case7BlockCache 79) case7BEntry240.2)))) = true := by decide +kernel

theorem case7SourceBlock79RowsPart8Item0 : case7RowOk ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart8Item0_batch).1).1)
theorem case7SourceBlock79KeysPart8Item0 : decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock79RowsPart8Item1 : case7RowOk ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock79KeysPart8Item1 : decide (((79,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock79RowsPart8Item2 : case7RowOk ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock79KeysPart8Item2 : decide (((79,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock79RowsPart8Item3 : case7RowOk ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock79KeysPart8Item3 : decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock79RowsPart8 : case7RowsForBlock79Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part8, List.all_cons, List.all_nil, case7SourceBlock79RowsPart8Item0, case7SourceBlock79RowsPart8Item1, case7SourceBlock79RowsPart8Item2, case7SourceBlock79RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock79KeysPart8 :
    case7RowsForBlock79Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart8Item0 (case7BoolAndTrue case7SourceBlock79KeysPart8Item1 (case7BoolAndTrue case7SourceBlock79KeysPart8Item2 (case7BoolAndTrue case7SourceBlock79KeysPart8Item3 rfl))))

theorem case7SourceBlock79RowsPart9Item0 : case7RowOk ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock79KeysPart9Item0 : decide (((79,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock79RowsPart9Item1 : case7RowOk ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock79KeysPart9Item1 : decide (((79,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock79RowsPart9Item2 : case7RowOk ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock79RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock79KeysPart9Item2 : decide (((79,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock79RowsPart9 : case7RowsForBlock79Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock79Part9, List.all_cons, List.all_nil, case7SourceBlock79RowsPart9Item0, case7SourceBlock79RowsPart9Item1, case7SourceBlock79RowsPart9Item2, Bool.true_and]

theorem case7SourceBlock79KeysPart9 :
    case7RowsForBlock79Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock79KeysPart9Item0 (case7BoolAndTrue case7SourceBlock79KeysPart9Item1 (case7BoolAndTrue case7SourceBlock79KeysPart9Item2 rfl)))

theorem case7SourceBlock79Rows :
    case7RangeCheck case7ActualBlockRowsOK 79 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock79.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock79RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock79RowsPart0 p hp

theorem case7SourceBlock79Keys :
    case7RangeCheck case7ActualBlockKeysOK 79 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock79.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock79KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock79KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
