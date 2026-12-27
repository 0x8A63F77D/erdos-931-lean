module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock78Enum :
    case4RangeCheck case4RowBlockCheck 78 1 = true :=
  case4BoundedRows_check 78 (by decide +kernel)

private theorem case4SourceBlock78RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry155.2)))) = true := by decide +kernel

theorem case4SourceBlock78RowsPart0Item0 : case4RowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock78KeysPart0Item0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock78RowsPart0Item1 : case4RowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock78KeysPart0Item1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock78RowsPart0Item2 : case4RowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock78KeysPart0Item2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock78RowsPart0Item3 : case4RowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock78KeysPart0Item3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock78RowsPart0 : case4RowsForBlock78Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part0, List.all_cons, List.all_nil, case4SourceBlock78RowsPart0Item0, case4SourceBlock78RowsPart0Item1, case4SourceBlock78RowsPart0Item2, case4SourceBlock78RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart0 :
    case4RowsForBlock78Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart0Item0 (case4BoolAndTrue case4SourceBlock78KeysPart0Item1 (case4BoolAndTrue case4SourceBlock78KeysPart0Item2 (case4BoolAndTrue case4SourceBlock78KeysPart0Item3 rfl))))

theorem case4SourceBlock78RowsPart1Item0 : case4RowOk ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock78KeysPart1Item0 : decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock78RowsPart1Item1 : case4RowOk ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock78KeysPart1Item1 : decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock78RowsPart1Item2 : case4RowOk ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock78KeysPart1Item2 : decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock78RowsPart1Item3 : case4RowOk ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock78KeysPart1Item3 : decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155 (by decide))

theorem case4SourceBlock78RowsPart1 : case4RowsForBlock78Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part1, List.all_cons, List.all_nil, case4SourceBlock78RowsPart1Item0, case4SourceBlock78RowsPart1Item1, case4SourceBlock78RowsPart1Item2, case4SourceBlock78RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart1 :
    case4RowsForBlock78Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart1Item0 (case4BoolAndTrue case4SourceBlock78KeysPart1Item1 (case4BoolAndTrue case4SourceBlock78KeysPart1Item2 (case4BoolAndTrue case4SourceBlock78KeysPart1Item3 rfl))))

private theorem case4SourceBlock78RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry156.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry157.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry160.2))) && (((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry161.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry162.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry163.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry164.2)))) = true := by decide +kernel

theorem case4SourceBlock78RowsPart2Item0 : case4RowOk ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock78KeysPart2Item0 : decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156 (by decide))

theorem case4SourceBlock78RowsPart2Item1 : case4RowOk ((78,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry157 case4BEntryMem157
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock78KeysPart2Item1 : decide (((78,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry157 case4BEntryMem157 (by decide))

theorem case4SourceBlock78RowsPart2Item2 : case4RowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock78KeysPart2Item2 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock78RowsPart2Item3 : case4RowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock78KeysPart2Item3 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock78RowsPart2 : case4RowsForBlock78Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part2, List.all_cons, List.all_nil, case4SourceBlock78RowsPart2Item0, case4SourceBlock78RowsPart2Item1, case4SourceBlock78RowsPart2Item2, case4SourceBlock78RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart2 :
    case4RowsForBlock78Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart2Item0 (case4BoolAndTrue case4SourceBlock78KeysPart2Item1 (case4BoolAndTrue case4SourceBlock78KeysPart2Item2 (case4BoolAndTrue case4SourceBlock78KeysPart2Item3 rfl))))

theorem case4SourceBlock78RowsPart3Item0 : case4RowOk ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock78KeysPart3Item0 : decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock78RowsPart3Item1 : case4RowOk ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock78KeysPart3Item1 : decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock78RowsPart3Item2 : case4RowOk ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock78KeysPart3Item2 : decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock78RowsPart3Item3 : case4RowOk ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock78KeysPart3Item3 : decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164 (by decide))

theorem case4SourceBlock78RowsPart3 : case4RowsForBlock78Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part3, List.all_cons, List.all_nil, case4SourceBlock78RowsPart3Item0, case4SourceBlock78RowsPart3Item1, case4SourceBlock78RowsPart3Item2, case4SourceBlock78RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart3 :
    case4RowsForBlock78Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart3Item0 (case4BoolAndTrue case4SourceBlock78KeysPart3Item1 (case4BoolAndTrue case4SourceBlock78KeysPart3Item2 (case4BoolAndTrue case4SourceBlock78KeysPart3Item3 rfl))))

private theorem case4SourceBlock78RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry165.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry166.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry169.2))) && (((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry171.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry172.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry173.2)))) = true := by decide +kernel

theorem case4SourceBlock78RowsPart4Item0 : case4RowOk ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock78KeysPart4Item0 : decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165 (by decide))

theorem case4SourceBlock78RowsPart4Item1 : case4RowOk ((78,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry166 case4BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock78KeysPart4Item1 : decide (((78,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry166 case4BEntryMem166 (by decide))

theorem case4SourceBlock78RowsPart4Item2 : case4RowOk ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock78KeysPart4Item2 : decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock78RowsPart4Item3 : case4RowOk ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock78KeysPart4Item3 : decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock78RowsPart4 : case4RowsForBlock78Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part4, List.all_cons, List.all_nil, case4SourceBlock78RowsPart4Item0, case4SourceBlock78RowsPart4Item1, case4SourceBlock78RowsPart4Item2, case4SourceBlock78RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart4 :
    case4RowsForBlock78Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart4Item0 (case4BoolAndTrue case4SourceBlock78KeysPart4Item1 (case4BoolAndTrue case4SourceBlock78KeysPart4Item2 (case4BoolAndTrue case4SourceBlock78KeysPart4Item3 rfl))))

theorem case4SourceBlock78RowsPart5Item0 : case4RowOk ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock78KeysPart5Item0 : decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock78RowsPart5Item1 : case4RowOk ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock78KeysPart5Item1 : decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171 (by decide))

theorem case4SourceBlock78RowsPart5Item2 : case4RowOk ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock78KeysPart5Item2 : decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172 (by decide))

theorem case4SourceBlock78RowsPart5Item3 : case4RowOk ((78,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry173 case4BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock78KeysPart5Item3 : decide (((78,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry173 case4BEntryMem173 (by decide))

theorem case4SourceBlock78RowsPart5 : case4RowsForBlock78Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part5, List.all_cons, List.all_nil, case4SourceBlock78RowsPart5Item0, case4SourceBlock78RowsPart5Item1, case4SourceBlock78RowsPart5Item2, case4SourceBlock78RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart5 :
    case4RowsForBlock78Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart5Item0 (case4BoolAndTrue case4SourceBlock78KeysPart5Item1 (case4BoolAndTrue case4SourceBlock78KeysPart5Item2 (case4BoolAndTrue case4SourceBlock78KeysPart5Item3 rfl))))

private theorem case4SourceBlock78RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry175.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry176.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry177.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry178.2))) && (((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry180.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry181.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry184.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry185.2)))) = true := by decide +kernel

theorem case4SourceBlock78RowsPart6Item0 : case4RowOk ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock78KeysPart6Item0 : decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock78RowsPart6Item1 : case4RowOk ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock78KeysPart6Item1 : decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176 (by decide))

theorem case4SourceBlock78RowsPart6Item2 : case4RowOk ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock78KeysPart6Item2 : decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177 (by decide))

theorem case4SourceBlock78RowsPart6Item3 : case4RowOk ((78,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry178 case4BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock78KeysPart6Item3 : decide (((78,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry178 case4BEntryMem178 (by decide))

theorem case4SourceBlock78RowsPart6 : case4RowsForBlock78Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part6, List.all_cons, List.all_nil, case4SourceBlock78RowsPart6Item0, case4SourceBlock78RowsPart6Item1, case4SourceBlock78RowsPart6Item2, case4SourceBlock78RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart6 :
    case4RowsForBlock78Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart6Item0 (case4BoolAndTrue case4SourceBlock78KeysPart6Item1 (case4BoolAndTrue case4SourceBlock78KeysPart6Item2 (case4BoolAndTrue case4SourceBlock78KeysPart6Item3 rfl))))

theorem case4SourceBlock78RowsPart7Item0 : case4RowOk ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock78KeysPart7Item0 : decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180 (by decide))

theorem case4SourceBlock78RowsPart7Item1 : case4RowOk ((78,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry181 case4BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock78KeysPart7Item1 : decide (((78,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry181 case4BEntryMem181 (by decide))

theorem case4SourceBlock78RowsPart7Item2 : case4RowOk ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock78KeysPart7Item2 : decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock78RowsPart7Item3 : case4RowOk ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock78KeysPart7Item3 : decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185 (by decide))

theorem case4SourceBlock78RowsPart7 : case4RowsForBlock78Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part7, List.all_cons, List.all_nil, case4SourceBlock78RowsPart7Item0, case4SourceBlock78RowsPart7Item1, case4SourceBlock78RowsPart7Item2, case4SourceBlock78RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart7 :
    case4RowsForBlock78Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart7Item0 (case4BoolAndTrue case4SourceBlock78KeysPart7Item1 (case4BoolAndTrue case4SourceBlock78KeysPart7Item2 (case4BoolAndTrue case4SourceBlock78KeysPart7Item3 rfl))))

private theorem case4SourceBlock78RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry186.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry187.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry188.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry190.2))) && (((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry191.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry192.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry194.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry197.2)))) = true := by decide +kernel

theorem case4SourceBlock78RowsPart8Item0 : case4RowOk ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock78KeysPart8Item0 : decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186 (by decide))

theorem case4SourceBlock78RowsPart8Item1 : case4RowOk ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry187 case4BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock78KeysPart8Item1 : decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry187 case4BEntryMem187 (by decide))

theorem case4SourceBlock78RowsPart8Item2 : case4RowOk ((78,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry188 case4BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock78KeysPart8Item2 : decide (((78,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry188 case4BEntryMem188 (by decide))

theorem case4SourceBlock78RowsPart8Item3 : case4RowOk ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock78KeysPart8Item3 : decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190 (by decide))

theorem case4SourceBlock78RowsPart8 : case4RowsForBlock78Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part8, List.all_cons, List.all_nil, case4SourceBlock78RowsPart8Item0, case4SourceBlock78RowsPart8Item1, case4SourceBlock78RowsPart8Item2, case4SourceBlock78RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart8 :
    case4RowsForBlock78Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart8Item0 (case4BoolAndTrue case4SourceBlock78KeysPart8Item1 (case4BoolAndTrue case4SourceBlock78KeysPart8Item2 (case4BoolAndTrue case4SourceBlock78KeysPart8Item3 rfl))))

theorem case4SourceBlock78RowsPart9Item0 : case4RowOk ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry191 case4BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock78KeysPart9Item0 : decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry191 case4BEntryMem191 (by decide))

theorem case4SourceBlock78RowsPart9Item1 : case4RowOk ((78,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry192 case4BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock78KeysPart9Item1 : decide (((78,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry192 case4BEntryMem192 (by decide))

theorem case4SourceBlock78RowsPart9Item2 : case4RowOk ((78,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry194 case4BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock78KeysPart9Item2 : decide (((78,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry194 case4BEntryMem194 (by decide))

theorem case4SourceBlock78RowsPart9Item3 : case4RowOk ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock78KeysPart9Item3 : decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197 (by decide))

theorem case4SourceBlock78RowsPart9 : case4RowsForBlock78Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part9, List.all_cons, List.all_nil, case4SourceBlock78RowsPart9Item0, case4SourceBlock78RowsPart9Item1, case4SourceBlock78RowsPart9Item2, case4SourceBlock78RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart9 :
    case4RowsForBlock78Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart9Item0 (case4BoolAndTrue case4SourceBlock78KeysPart9Item1 (case4BoolAndTrue case4SourceBlock78KeysPart9Item2 (case4BoolAndTrue case4SourceBlock78KeysPart9Item3 rfl))))

private theorem case4SourceBlock78RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry198.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry199.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry200.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry203.2))) && (((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry204.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry210.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry212.2)))) = true := by decide +kernel

theorem case4SourceBlock78RowsPart10Item0 : case4RowOk ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock78KeysPart10Item0 : decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198 (by decide))

theorem case4SourceBlock78RowsPart10Item1 : case4RowOk ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry199 case4BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock78KeysPart10Item1 : decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry199 case4BEntryMem199 (by decide))

theorem case4SourceBlock78RowsPart10Item2 : case4RowOk ((78,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry200 case4BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock78KeysPart10Item2 : decide (((78,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry200 case4BEntryMem200 (by decide))

theorem case4SourceBlock78RowsPart10Item3 : case4RowOk ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry203 case4BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock78KeysPart10Item3 : decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry203 case4BEntryMem203 (by decide))

theorem case4SourceBlock78RowsPart10 : case4RowsForBlock78Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part10, List.all_cons, List.all_nil, case4SourceBlock78RowsPart10Item0, case4SourceBlock78RowsPart10Item1, case4SourceBlock78RowsPart10Item2, case4SourceBlock78RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart10 :
    case4RowsForBlock78Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart10Item0 (case4BoolAndTrue case4SourceBlock78KeysPart10Item1 (case4BoolAndTrue case4SourceBlock78KeysPart10Item2 (case4BoolAndTrue case4SourceBlock78KeysPart10Item3 rfl))))

theorem case4SourceBlock78RowsPart11Item0 : case4RowOk ((78,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry204 case4BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock78KeysPart11Item0 : decide (((78,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry204 case4BEntryMem204 (by decide))

theorem case4SourceBlock78RowsPart11Item1 : case4RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock78KeysPart11Item1 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock78RowsPart11Item2 : case4RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock78KeysPart11Item2 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock78RowsPart11Item3 : case4RowOk ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock78KeysPart11Item3 : decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock78RowsPart11 : case4RowsForBlock78Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part11, List.all_cons, List.all_nil, case4SourceBlock78RowsPart11Item0, case4SourceBlock78RowsPart11Item1, case4SourceBlock78RowsPart11Item2, case4SourceBlock78RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart11 :
    case4RowsForBlock78Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart11Item0 (case4BoolAndTrue case4SourceBlock78KeysPart11Item1 (case4BoolAndTrue case4SourceBlock78KeysPart11Item2 (case4BoolAndTrue case4SourceBlock78KeysPart11Item3 rfl))))

private theorem case4SourceBlock78RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry213.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry214.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry215.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry217.2))) && (((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry219.2)) && ((sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry222.2)))) = true := by decide +kernel

theorem case4SourceBlock78RowsPart12Item0 : case4RowOk ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock78KeysPart12Item0 : decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock78RowsPart12Item1 : case4RowOk ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock78KeysPart12Item1 : decide (((78,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock78RowsPart12Item2 : case4RowOk ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock78KeysPart12Item2 : decide (((78,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock78RowsPart12Item3 : case4RowOk ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock78KeysPart12Item3 : decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock78RowsPart12 : case4RowsForBlock78Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part12, List.all_cons, List.all_nil, case4SourceBlock78RowsPart12Item0, case4SourceBlock78RowsPart12Item1, case4SourceBlock78RowsPart12Item2, case4SourceBlock78RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart12 :
    case4RowsForBlock78Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart12Item0 (case4BoolAndTrue case4SourceBlock78KeysPart12Item1 (case4BoolAndTrue case4SourceBlock78KeysPart12Item2 (case4BoolAndTrue case4SourceBlock78KeysPart12Item3 rfl))))

theorem case4SourceBlock78RowsPart13Item0 : case4RowOk ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock78KeysPart13Item0 : decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock78RowsPart13Item1 : case4RowOk ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock78KeysPart13Item1 : decide (((78,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock78RowsPart13Item2 : case4RowOk ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock78KeysPart13Item2 : decide (((78,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock78RowsPart13Item3 : case4RowOk ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock78RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock78KeysPart13Item3 : decide (((78,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock78RowsPart13 : case4RowsForBlock78Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part13, List.all_cons, List.all_nil, case4SourceBlock78RowsPart13Item0, case4SourceBlock78RowsPart13Item1, case4SourceBlock78RowsPart13Item2, case4SourceBlock78RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock78KeysPart13 :
    case4RowsForBlock78Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((78,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart13Item0 (case4BoolAndTrue case4SourceBlock78KeysPart13Item1 (case4BoolAndTrue case4SourceBlock78KeysPart13Item2 (case4BoolAndTrue case4SourceBlock78KeysPart13Item3 rfl))))

private theorem case4SourceBlock78RowsPart14Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 78) case4BEntry223.2) = true := by decide +kernel

theorem case4SourceBlock78RowsPart14Item0 : case4RowOk ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero case4SourceBlock78RowsPart14Item0_batch)
theorem case4SourceBlock78KeysPart14Item0 : decide (((78,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((78,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock78RowsPart14 : case4RowsForBlock78Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock78Part14, List.all_cons, List.all_nil, case4SourceBlock78RowsPart14Item0, Bool.true_and]

theorem case4SourceBlock78KeysPart14 :
    case4RowsForBlock78Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((78,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock78KeysPart14Item0 rfl)

theorem case4SourceBlock78Rows :
    case4RangeCheck case4ActualBlockRowsOK 78 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock78.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock78RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock78RowsPart0 p hp

theorem case4SourceBlock78Keys :
    case4RangeCheck case4ActualBlockKeysOK 78 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock78.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock78 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock78KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock78KeysPart0 p hp


theorem case4SourceBlock79Enum :
    case4RangeCheck case4RowBlockCheck 79 1 = true :=
  case4BoundedRows_check 79 (by decide +kernel)

private theorem case4SourceBlock79RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry155.2)))) = true := by decide +kernel

theorem case4SourceBlock79RowsPart0Item0 : case4RowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock79KeysPart0Item0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock79RowsPart0Item1 : case4RowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock79KeysPart0Item1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock79RowsPart0Item2 : case4RowOk ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock79KeysPart0Item2 : decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock79RowsPart0Item3 : case4RowOk ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock79KeysPart0Item3 : decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock79RowsPart0 : case4RowsForBlock79Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part0, List.all_cons, List.all_nil, case4SourceBlock79RowsPart0Item0, case4SourceBlock79RowsPart0Item1, case4SourceBlock79RowsPart0Item2, case4SourceBlock79RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart0 :
    case4RowsForBlock79Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart0Item0 (case4BoolAndTrue case4SourceBlock79KeysPart0Item1 (case4BoolAndTrue case4SourceBlock79KeysPart0Item2 (case4BoolAndTrue case4SourceBlock79KeysPart0Item3 rfl))))

theorem case4SourceBlock79RowsPart1Item0 : case4RowOk ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock79KeysPart1Item0 : decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock79RowsPart1Item1 : case4RowOk ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock79KeysPart1Item1 : decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock79RowsPart1Item2 : case4RowOk ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock79KeysPart1Item2 : decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock79RowsPart1Item3 : case4RowOk ((79,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock79KeysPart1Item3 : decide (((79,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155 (by decide))

theorem case4SourceBlock79RowsPart1 : case4RowsForBlock79Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part1, List.all_cons, List.all_nil, case4SourceBlock79RowsPart1Item0, case4SourceBlock79RowsPart1Item1, case4SourceBlock79RowsPart1Item2, case4SourceBlock79RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart1 :
    case4RowsForBlock79Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart1Item0 (case4BoolAndTrue case4SourceBlock79KeysPart1Item1 (case4BoolAndTrue case4SourceBlock79KeysPart1Item2 (case4BoolAndTrue case4SourceBlock79KeysPart1Item3 rfl))))

private theorem case4SourceBlock79RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry160.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry161.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry162.2))) && (((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry163.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry164.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry169.2)))) = true := by decide +kernel

theorem case4SourceBlock79RowsPart2Item0 : case4RowOk ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock79KeysPart2Item0 : decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock79RowsPart2Item1 : case4RowOk ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock79KeysPart2Item1 : decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock79RowsPart2Item2 : case4RowOk ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock79KeysPart2Item2 : decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock79RowsPart2Item3 : case4RowOk ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock79KeysPart2Item3 : decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock79RowsPart2 : case4RowsForBlock79Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part2, List.all_cons, List.all_nil, case4SourceBlock79RowsPart2Item0, case4SourceBlock79RowsPart2Item1, case4SourceBlock79RowsPart2Item2, case4SourceBlock79RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart2 :
    case4RowsForBlock79Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart2Item0 (case4BoolAndTrue case4SourceBlock79KeysPart2Item1 (case4BoolAndTrue case4SourceBlock79KeysPart2Item2 (case4BoolAndTrue case4SourceBlock79KeysPart2Item3 rfl))))

theorem case4SourceBlock79RowsPart3Item0 : case4RowOk ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock79KeysPart3Item0 : decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock79RowsPart3Item1 : case4RowOk ((79,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock79KeysPart3Item1 : decide (((79,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164 (by decide))

theorem case4SourceBlock79RowsPart3Item2 : case4RowOk ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock79KeysPart3Item2 : decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock79RowsPart3Item3 : case4RowOk ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock79KeysPart3Item3 : decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock79RowsPart3 : case4RowsForBlock79Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part3, List.all_cons, List.all_nil, case4SourceBlock79RowsPart3Item0, case4SourceBlock79RowsPart3Item1, case4SourceBlock79RowsPart3Item2, case4SourceBlock79RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart3 :
    case4RowsForBlock79Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart3Item0 (case4BoolAndTrue case4SourceBlock79KeysPart3Item1 (case4BoolAndTrue case4SourceBlock79KeysPart3Item2 (case4BoolAndTrue case4SourceBlock79KeysPart3Item3 rfl))))

private theorem case4SourceBlock79RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry171.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry175.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry176.2))) && (((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry184.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry197.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry198.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry210.2)))) = true := by decide +kernel

theorem case4SourceBlock79RowsPart4Item0 : case4RowOk ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock79KeysPart4Item0 : decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock79RowsPart4Item1 : case4RowOk ((79,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock79KeysPart4Item1 : decide (((79,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171 (by decide))

theorem case4SourceBlock79RowsPart4Item2 : case4RowOk ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock79KeysPart4Item2 : decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock79RowsPart4Item3 : case4RowOk ((79,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock79KeysPart4Item3 : decide (((79,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176 (by decide))

theorem case4SourceBlock79RowsPart4 : case4RowsForBlock79Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part4, List.all_cons, List.all_nil, case4SourceBlock79RowsPart4Item0, case4SourceBlock79RowsPart4Item1, case4SourceBlock79RowsPart4Item2, case4SourceBlock79RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart4 :
    case4RowsForBlock79Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart4Item0 (case4BoolAndTrue case4SourceBlock79KeysPart4Item1 (case4BoolAndTrue case4SourceBlock79KeysPart4Item2 (case4BoolAndTrue case4SourceBlock79KeysPart4Item3 rfl))))

theorem case4SourceBlock79RowsPart5Item0 : case4RowOk ((79,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock79KeysPart5Item0 : decide (((79,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock79RowsPart5Item1 : case4RowOk ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock79KeysPart5Item1 : decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197 (by decide))

theorem case4SourceBlock79RowsPart5Item2 : case4RowOk ((79,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock79KeysPart5Item2 : decide (((79,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198 (by decide))

theorem case4SourceBlock79RowsPart5Item3 : case4RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock79KeysPart5Item3 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock79RowsPart5 : case4RowsForBlock79Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part5, List.all_cons, List.all_nil, case4SourceBlock79RowsPart5Item0, case4SourceBlock79RowsPart5Item1, case4SourceBlock79RowsPart5Item2, case4SourceBlock79RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart5 :
    case4RowsForBlock79Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart5Item0 (case4BoolAndTrue case4SourceBlock79KeysPart5Item1 (case4BoolAndTrue case4SourceBlock79KeysPart5Item2 (case4BoolAndTrue case4SourceBlock79KeysPart5Item3 rfl))))

private theorem case4SourceBlock79RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry212.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry213.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry214.2))) && (((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry215.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry216.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock79RowsPart6Item0 : case4RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock79KeysPart6Item0 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock79RowsPart6Item1 : case4RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock79KeysPart6Item1 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock79RowsPart6Item2 : case4RowOk ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock79KeysPart6Item2 : decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock79RowsPart6Item3 : case4RowOk ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock79KeysPart6Item3 : decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock79RowsPart6 : case4RowsForBlock79Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part6, List.all_cons, List.all_nil, case4SourceBlock79RowsPart6Item0, case4SourceBlock79RowsPart6Item1, case4SourceBlock79RowsPart6Item2, case4SourceBlock79RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart6 :
    case4RowsForBlock79Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart6Item0 (case4BoolAndTrue case4SourceBlock79KeysPart6Item1 (case4BoolAndTrue case4SourceBlock79KeysPart6Item2 (case4BoolAndTrue case4SourceBlock79KeysPart6Item3 rfl))))

theorem case4SourceBlock79RowsPart7Item0 : case4RowOk ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock79KeysPart7Item0 : decide (((79,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock79RowsPart7Item1 : case4RowOk ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock79KeysPart7Item1 : decide (((79,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock79RowsPart7Item2 : case4RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock79KeysPart7Item2 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock79RowsPart7Item3 : case4RowOk ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock79KeysPart7Item3 : decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock79RowsPart7 : case4RowsForBlock79Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part7, List.all_cons, List.all_nil, case4SourceBlock79RowsPart7Item0, case4SourceBlock79RowsPart7Item1, case4SourceBlock79RowsPart7Item2, case4SourceBlock79RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart7 :
    case4RowsForBlock79Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart7Item0 (case4BoolAndTrue case4SourceBlock79KeysPart7Item1 (case4BoolAndTrue case4SourceBlock79KeysPart7Item2 (case4BoolAndTrue case4SourceBlock79KeysPart7Item3 rfl))))

private theorem case4SourceBlock79RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry220.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry221.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry222.2))) && (((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry223.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry224.2)) && ((sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry225.2) && (sparseRow (case4LookupBlock case4BlockCache 79) case4BEntry226.2)))) = true := by decide +kernel

theorem case4SourceBlock79RowsPart8Item0 : case4RowOk ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock79KeysPart8Item0 : decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock79RowsPart8Item1 : case4RowOk ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock79KeysPart8Item1 : decide (((79,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock79RowsPart8Item2 : case4RowOk ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock79KeysPart8Item2 : decide (((79,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock79RowsPart8Item3 : case4RowOk ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock79KeysPart8Item3 : decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock79RowsPart8 : case4RowsForBlock79Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part8, List.all_cons, List.all_nil, case4SourceBlock79RowsPart8Item0, case4SourceBlock79RowsPart8Item1, case4SourceBlock79RowsPart8Item2, case4SourceBlock79RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart8 :
    case4RowsForBlock79Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart8Item0 (case4BoolAndTrue case4SourceBlock79KeysPart8Item1 (case4BoolAndTrue case4SourceBlock79KeysPart8Item2 (case4BoolAndTrue case4SourceBlock79KeysPart8Item3 rfl))))

theorem case4SourceBlock79RowsPart9Item0 : case4RowOk ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock79KeysPart9Item0 : decide (((79,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock79RowsPart9Item1 : case4RowOk ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock79KeysPart9Item1 : decide (((79,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock79RowsPart9Item2 : case4RowOk ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock79KeysPart9Item2 : decide (((79,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock79RowsPart9Item3 : case4RowOk ((79,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((79,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock79RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock79KeysPart9Item3 : decide (((79,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((79,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock79RowsPart9 : case4RowsForBlock79Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock79Part9, List.all_cons, List.all_nil, case4SourceBlock79RowsPart9Item0, case4SourceBlock79RowsPart9Item1, case4SourceBlock79RowsPart9Item2, case4SourceBlock79RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock79KeysPart9 :
    case4RowsForBlock79Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((79,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((79,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock79KeysPart9Item0 (case4BoolAndTrue case4SourceBlock79KeysPart9Item1 (case4BoolAndTrue case4SourceBlock79KeysPart9Item2 (case4BoolAndTrue case4SourceBlock79KeysPart9Item3 rfl))))

theorem case4SourceBlock79Rows :
    case4RangeCheck case4ActualBlockRowsOK 79 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock79.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock79RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock79RowsPart0 p hp

theorem case4SourceBlock79Keys :
    case4RangeCheck case4ActualBlockKeysOK 79 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock79.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock79 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock79KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock79KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
