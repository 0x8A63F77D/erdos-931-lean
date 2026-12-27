module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock73Enum :
    case4RangeCheck case4RowBlockCheck 73 1 = true :=
  case4BoundedRows_check 73 (by decide +kernel)

private theorem case4SourceBlock73RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry155.2)))) = true := by decide +kernel

theorem case4SourceBlock73RowsPart0Item0 : case4RowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock73KeysPart0Item0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock73RowsPart0Item1 : case4RowOk ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock73KeysPart0Item1 : decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock73RowsPart0Item2 : case4RowOk ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock73KeysPart0Item2 : decide (((73,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock73RowsPart0Item3 : case4RowOk ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock73KeysPart0Item3 : decide (((73,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock73RowsPart0 : case4RowsForBlock73Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part0, List.all_cons, List.all_nil, case4SourceBlock73RowsPart0Item0, case4SourceBlock73RowsPart0Item1, case4SourceBlock73RowsPart0Item2, case4SourceBlock73RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart0 :
    case4RowsForBlock73Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart0Item0 (case4BoolAndTrue case4SourceBlock73KeysPart0Item1 (case4BoolAndTrue case4SourceBlock73KeysPart0Item2 (case4BoolAndTrue case4SourceBlock73KeysPart0Item3 rfl))))

theorem case4SourceBlock73RowsPart1Item0 : case4RowOk ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock73KeysPart1Item0 : decide (((73,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock73RowsPart1Item1 : case4RowOk ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock73KeysPart1Item1 : decide (((73,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock73RowsPart1Item2 : case4RowOk ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock73KeysPart1Item2 : decide (((73,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock73RowsPart1Item3 : case4RowOk ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock73KeysPart1Item3 : decide (((73,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155 (by decide))

theorem case4SourceBlock73RowsPart1 : case4RowsForBlock73Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part1, List.all_cons, List.all_nil, case4SourceBlock73RowsPart1Item0, case4SourceBlock73RowsPart1Item1, case4SourceBlock73RowsPart1Item2, case4SourceBlock73RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart1 :
    case4RowsForBlock73Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart1Item0 (case4BoolAndTrue case4SourceBlock73KeysPart1Item1 (case4BoolAndTrue case4SourceBlock73KeysPart1Item2 (case4BoolAndTrue case4SourceBlock73KeysPart1Item3 rfl))))

private theorem case4SourceBlock73RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry156.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry159.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry161.2))) && (((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry162.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry163.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry164.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry165.2)))) = true := by decide +kernel

theorem case4SourceBlock73RowsPart2Item0 : case4RowOk ((73,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock73KeysPart2Item0 : decide (((73,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156 (by decide))

theorem case4SourceBlock73RowsPart2Item1 : case4RowOk ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock73KeysPart2Item1 : decide (((73,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock73RowsPart2Item2 : case4RowOk ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock73KeysPart2Item2 : decide (((73,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock73RowsPart2Item3 : case4RowOk ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock73KeysPart2Item3 : decide (((73,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock73RowsPart2 : case4RowsForBlock73Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part2, List.all_cons, List.all_nil, case4SourceBlock73RowsPart2Item0, case4SourceBlock73RowsPart2Item1, case4SourceBlock73RowsPart2Item2, case4SourceBlock73RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart2 :
    case4RowsForBlock73Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart2Item0 (case4BoolAndTrue case4SourceBlock73KeysPart2Item1 (case4BoolAndTrue case4SourceBlock73KeysPart2Item2 (case4BoolAndTrue case4SourceBlock73KeysPart2Item3 rfl))))

theorem case4SourceBlock73RowsPart3Item0 : case4RowOk ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock73KeysPart3Item0 : decide (((73,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock73RowsPart3Item1 : case4RowOk ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock73KeysPart3Item1 : decide (((73,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock73RowsPart3Item2 : case4RowOk ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock73KeysPart3Item2 : decide (((73,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164 (by decide))

theorem case4SourceBlock73RowsPart3Item3 : case4RowOk ((73,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock73KeysPart3Item3 : decide (((73,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165 (by decide))

theorem case4SourceBlock73RowsPart3 : case4RowsForBlock73Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part3, List.all_cons, List.all_nil, case4SourceBlock73RowsPart3Item0, case4SourceBlock73RowsPart3Item1, case4SourceBlock73RowsPart3Item2, case4SourceBlock73RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart3 :
    case4RowsForBlock73Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart3Item0 (case4BoolAndTrue case4SourceBlock73KeysPart3Item1 (case4BoolAndTrue case4SourceBlock73KeysPart3Item2 (case4BoolAndTrue case4SourceBlock73KeysPart3Item3 rfl))))

private theorem case4SourceBlock73RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry169.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry171.2))) && (((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry172.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry175.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry176.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry177.2)))) = true := by decide +kernel

theorem case4SourceBlock73RowsPart4Item0 : case4RowOk ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock73KeysPart4Item0 : decide (((73,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock73RowsPart4Item1 : case4RowOk ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock73KeysPart4Item1 : decide (((73,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock73RowsPart4Item2 : case4RowOk ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock73KeysPart4Item2 : decide (((73,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock73RowsPart4Item3 : case4RowOk ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock73KeysPart4Item3 : decide (((73,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171 (by decide))

theorem case4SourceBlock73RowsPart4 : case4RowsForBlock73Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part4, List.all_cons, List.all_nil, case4SourceBlock73RowsPart4Item0, case4SourceBlock73RowsPart4Item1, case4SourceBlock73RowsPart4Item2, case4SourceBlock73RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart4 :
    case4RowsForBlock73Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart4Item0 (case4BoolAndTrue case4SourceBlock73KeysPart4Item1 (case4BoolAndTrue case4SourceBlock73KeysPart4Item2 (case4BoolAndTrue case4SourceBlock73KeysPart4Item3 rfl))))

theorem case4SourceBlock73RowsPart5Item0 : case4RowOk ((73,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock73KeysPart5Item0 : decide (((73,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172 (by decide))

theorem case4SourceBlock73RowsPart5Item1 : case4RowOk ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock73KeysPart5Item1 : decide (((73,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock73RowsPart5Item2 : case4RowOk ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock73KeysPart5Item2 : decide (((73,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176 (by decide))

theorem case4SourceBlock73RowsPart5Item3 : case4RowOk ((73,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock73KeysPart5Item3 : decide (((73,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177 (by decide))

theorem case4SourceBlock73RowsPart5 : case4RowsForBlock73Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part5, List.all_cons, List.all_nil, case4SourceBlock73RowsPart5Item0, case4SourceBlock73RowsPart5Item1, case4SourceBlock73RowsPart5Item2, case4SourceBlock73RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart5 :
    case4RowsForBlock73Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart5Item0 (case4BoolAndTrue case4SourceBlock73KeysPart5Item1 (case4BoolAndTrue case4SourceBlock73KeysPart5Item2 (case4BoolAndTrue case4SourceBlock73KeysPart5Item3 rfl))))

private theorem case4SourceBlock73RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry180.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry184.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry185.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry197.2))) && (((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry198.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry199.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry200.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry203.2)))) = true := by decide +kernel

theorem case4SourceBlock73RowsPart6Item0 : case4RowOk ((73,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock73KeysPart6Item0 : decide (((73,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180 (by decide))

theorem case4SourceBlock73RowsPart6Item1 : case4RowOk ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock73KeysPart6Item1 : decide (((73,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock73RowsPart6Item2 : case4RowOk ((73,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock73KeysPart6Item2 : decide (((73,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185 (by decide))

theorem case4SourceBlock73RowsPart6Item3 : case4RowOk ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock73KeysPart6Item3 : decide (((73,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197 (by decide))

theorem case4SourceBlock73RowsPart6 : case4RowsForBlock73Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part6, List.all_cons, List.all_nil, case4SourceBlock73RowsPart6Item0, case4SourceBlock73RowsPart6Item1, case4SourceBlock73RowsPart6Item2, case4SourceBlock73RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart6 :
    case4RowsForBlock73Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart6Item0 (case4BoolAndTrue case4SourceBlock73KeysPart6Item1 (case4BoolAndTrue case4SourceBlock73KeysPart6Item2 (case4BoolAndTrue case4SourceBlock73KeysPart6Item3 rfl))))

theorem case4SourceBlock73RowsPart7Item0 : case4RowOk ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock73KeysPart7Item0 : decide (((73,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198 (by decide))

theorem case4SourceBlock73RowsPart7Item1 : case4RowOk ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry199 case4BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock73KeysPart7Item1 : decide (((73,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry199 case4BEntryMem199 (by decide))

theorem case4SourceBlock73RowsPart7Item2 : case4RowOk ((73,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry200 case4BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock73KeysPart7Item2 : decide (((73,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry200 case4BEntryMem200 (by decide))

theorem case4SourceBlock73RowsPart7Item3 : case4RowOk ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry203 case4BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock73KeysPart7Item3 : decide (((73,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry203 case4BEntryMem203 (by decide))

theorem case4SourceBlock73RowsPart7 : case4RowsForBlock73Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part7, List.all_cons, List.all_nil, case4SourceBlock73RowsPart7Item0, case4SourceBlock73RowsPart7Item1, case4SourceBlock73RowsPart7Item2, case4SourceBlock73RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart7 :
    case4RowsForBlock73Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart7Item0 (case4BoolAndTrue case4SourceBlock73KeysPart7Item1 (case4BoolAndTrue case4SourceBlock73KeysPart7Item2 (case4BoolAndTrue case4SourceBlock73KeysPart7Item3 rfl))))

private theorem case4SourceBlock73RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry204.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry210.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry212.2))) && (((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry213.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry214.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry215.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry216.2)))) = true := by decide +kernel

theorem case4SourceBlock73RowsPart8Item0 : case4RowOk ((73,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry204 case4BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock73KeysPart8Item0 : decide (((73,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry204 case4BEntryMem204 (by decide))

theorem case4SourceBlock73RowsPart8Item1 : case4RowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock73KeysPart8Item1 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock73RowsPart8Item2 : case4RowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock73KeysPart8Item2 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock73RowsPart8Item3 : case4RowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock73KeysPart8Item3 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock73RowsPart8 : case4RowsForBlock73Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part8, List.all_cons, List.all_nil, case4SourceBlock73RowsPart8Item0, case4SourceBlock73RowsPart8Item1, case4SourceBlock73RowsPart8Item2, case4SourceBlock73RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart8 :
    case4RowsForBlock73Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart8Item0 (case4BoolAndTrue case4SourceBlock73KeysPart8Item1 (case4BoolAndTrue case4SourceBlock73KeysPart8Item2 (case4BoolAndTrue case4SourceBlock73KeysPart8Item3 rfl))))

theorem case4SourceBlock73RowsPart9Item0 : case4RowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock73KeysPart9Item0 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock73RowsPart9Item1 : case4RowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock73KeysPart9Item1 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock73RowsPart9Item2 : case4RowOk ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock73KeysPart9Item2 : decide (((73,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock73RowsPart9Item3 : case4RowOk ((73,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock73KeysPart9Item3 : decide (((73,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock73RowsPart9 : case4RowsForBlock73Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part9, List.all_cons, List.all_nil, case4SourceBlock73RowsPart9Item0, case4SourceBlock73RowsPart9Item1, case4SourceBlock73RowsPart9Item2, case4SourceBlock73RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart9 :
    case4RowsForBlock73Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart9Item0 (case4BoolAndTrue case4SourceBlock73KeysPart9Item1 (case4BoolAndTrue case4SourceBlock73KeysPart9Item2 (case4BoolAndTrue case4SourceBlock73KeysPart9Item3 rfl))))

private theorem case4SourceBlock73RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry228.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry219.2))) && (((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry221.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry229.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry222.2)))) = true := by decide +kernel

theorem case4SourceBlock73RowsPart10Item0 : case4RowOk ((73,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock73KeysPart10Item0 : decide (((73,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock73RowsPart10Item1 : case4RowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock73KeysPart10Item1 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock73RowsPart10Item2 : case4RowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock73KeysPart10Item2 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock73RowsPart10Item3 : case4RowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock73KeysPart10Item3 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock73RowsPart10 : case4RowsForBlock73Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part10, List.all_cons, List.all_nil, case4SourceBlock73RowsPart10Item0, case4SourceBlock73RowsPart10Item1, case4SourceBlock73RowsPart10Item2, case4SourceBlock73RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart10 :
    case4RowsForBlock73Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart10Item0 (case4BoolAndTrue case4SourceBlock73KeysPart10Item1 (case4BoolAndTrue case4SourceBlock73KeysPart10Item2 (case4BoolAndTrue case4SourceBlock73KeysPart10Item3 rfl))))

theorem case4SourceBlock73RowsPart11Item0 : case4RowOk ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock73KeysPart11Item0 : decide (((73,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock73RowsPart11Item1 : case4RowOk ((73,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock73KeysPart11Item1 : decide (((73,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock73RowsPart11Item2 : case4RowOk ((73,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock73KeysPart11Item2 : decide (((73,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock73RowsPart11Item3 : case4RowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock73KeysPart11Item3 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock73RowsPart11 : case4RowsForBlock73Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part11, List.all_cons, List.all_nil, case4SourceBlock73RowsPart11Item0, case4SourceBlock73RowsPart11Item1, case4SourceBlock73RowsPart11Item2, case4SourceBlock73RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart11 :
    case4RowsForBlock73Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart11Item0 (case4BoolAndTrue case4SourceBlock73KeysPart11Item1 (case4BoolAndTrue case4SourceBlock73KeysPart11Item2 (case4BoolAndTrue case4SourceBlock73KeysPart11Item3 rfl))))

private theorem case4SourceBlock73RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry223.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry224.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry230.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry225.2))) && (((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry231.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry226.2)) && ((sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry227.2) && (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry232.2)))) = true := by decide +kernel

theorem case4SourceBlock73RowsPart12Item0 : case4RowOk ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock73KeysPart12Item0 : decide (((73,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock73RowsPart12Item1 : case4RowOk ((73,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock73KeysPart12Item1 : decide (((73,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock73RowsPart12Item2 : case4RowOk ((73,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock73KeysPart12Item2 : decide (((73,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock73RowsPart12Item3 : case4RowOk ((73,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock73KeysPart12Item3 : decide (((73,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock73RowsPart12 : case4RowsForBlock73Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part12, List.all_cons, List.all_nil, case4SourceBlock73RowsPart12Item0, case4SourceBlock73RowsPart12Item1, case4SourceBlock73RowsPart12Item2, case4SourceBlock73RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart12 :
    case4RowsForBlock73Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart12Item0 (case4BoolAndTrue case4SourceBlock73KeysPart12Item1 (case4BoolAndTrue case4SourceBlock73KeysPart12Item2 (case4BoolAndTrue case4SourceBlock73KeysPart12Item3 rfl))))

theorem case4SourceBlock73RowsPart13Item0 : case4RowOk ((73,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock73KeysPart13Item0 : decide (((73,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock73RowsPart13Item1 : case4RowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock73KeysPart13Item1 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock73RowsPart13Item2 : case4RowOk ((73,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock73KeysPart13Item2 : decide (((73,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock73RowsPart13Item3 : case4RowOk ((73,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock73RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock73KeysPart13Item3 : decide (((73,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232 (by decide))

theorem case4SourceBlock73RowsPart13 : case4RowsForBlock73Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part13, List.all_cons, List.all_nil, case4SourceBlock73RowsPart13Item0, case4SourceBlock73RowsPart13Item1, case4SourceBlock73RowsPart13Item2, case4SourceBlock73RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock73KeysPart13 :
    case4RowsForBlock73Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((73,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart13Item0 (case4BoolAndTrue case4SourceBlock73KeysPart13Item1 (case4BoolAndTrue case4SourceBlock73KeysPart13Item2 (case4BoolAndTrue case4SourceBlock73KeysPart13Item3 rfl))))

private theorem case4SourceBlock73RowsPart14Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 73) case4BEntry233.2) = true := by decide +kernel

theorem case4SourceBlock73RowsPart14Item0 : case4RowOk ((73,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((73,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233
    (by decide) (sparseRow_zero case4SourceBlock73RowsPart14Item0_batch)
theorem case4SourceBlock73KeysPart14Item0 : decide (((73,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((73,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233 (by decide))

theorem case4SourceBlock73RowsPart14 : case4RowsForBlock73Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock73Part14, List.all_cons, List.all_nil, case4SourceBlock73RowsPart14Item0, Bool.true_and]

theorem case4SourceBlock73KeysPart14 :
    case4RowsForBlock73Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((73,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock73KeysPart14Item0 rfl)

theorem case4SourceBlock73Rows :
    case4RangeCheck case4ActualBlockRowsOK 73 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock73.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock73 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock73RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock73RowsPart0 p hp

theorem case4SourceBlock73Keys :
    case4RangeCheck case4ActualBlockKeysOK 73 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock73.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock73 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock73KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock73KeysPart0 p hp


theorem case4SourceBlock74Enum :
    case4RangeCheck case4RowBlockCheck 74 1 = true :=
  case4BoundedRows_check 74 (by decide +kernel)

private theorem case4SourceBlock74RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry159.2)))) = true := by decide +kernel

theorem case4SourceBlock74RowsPart0Item0 : case4RowOk ((74,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock74KeysPart0Item0 : decide (((74,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock74RowsPart0Item1 : case4RowOk ((74,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock74KeysPart0Item1 : decide (((74,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock74RowsPart0Item2 : case4RowOk ((74,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock74KeysPart0Item2 : decide (((74,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock74RowsPart0Item3 : case4RowOk ((74,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock74KeysPart0Item3 : decide (((74,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock74RowsPart0 : case4RowsForBlock74Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part0, List.all_cons, List.all_nil, case4SourceBlock74RowsPart0Item0, case4SourceBlock74RowsPart0Item1, case4SourceBlock74RowsPart0Item2, case4SourceBlock74RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart0 :
    case4RowsForBlock74Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart0Item0 (case4BoolAndTrue case4SourceBlock74KeysPart0Item1 (case4BoolAndTrue case4SourceBlock74KeysPart0Item2 (case4BoolAndTrue case4SourceBlock74KeysPart0Item3 rfl))))

theorem case4SourceBlock74RowsPart1Item0 : case4RowOk ((74,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock74KeysPart1Item0 : decide (((74,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock74RowsPart1Item1 : case4RowOk ((74,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock74KeysPart1Item1 : decide (((74,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock74RowsPart1Item2 : case4RowOk ((74,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock74KeysPart1Item2 : decide (((74,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock74RowsPart1Item3 : case4RowOk ((74,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock74KeysPart1Item3 : decide (((74,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock74RowsPart1 : case4RowsForBlock74Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part1, List.all_cons, List.all_nil, case4SourceBlock74RowsPart1Item0, case4SourceBlock74RowsPart1Item1, case4SourceBlock74RowsPart1Item2, case4SourceBlock74RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart1 :
    case4RowsForBlock74Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart1Item0 (case4BoolAndTrue case4SourceBlock74KeysPart1Item1 (case4BoolAndTrue case4SourceBlock74KeysPart1Item2 (case4BoolAndTrue case4SourceBlock74KeysPart1Item3 rfl))))

private theorem case4SourceBlock74RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry161.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry162.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry163.2))) && (((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry169.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry175.2)))) = true := by decide +kernel

theorem case4SourceBlock74RowsPart2Item0 : case4RowOk ((74,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock74KeysPart2Item0 : decide (((74,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock74RowsPart2Item1 : case4RowOk ((74,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock74KeysPart2Item1 : decide (((74,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock74RowsPart2Item2 : case4RowOk ((74,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock74KeysPart2Item2 : decide (((74,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock74RowsPart2Item3 : case4RowOk ((74,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock74KeysPart2Item3 : decide (((74,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock74RowsPart2 : case4RowsForBlock74Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part2, List.all_cons, List.all_nil, case4SourceBlock74RowsPart2Item0, case4SourceBlock74RowsPart2Item1, case4SourceBlock74RowsPart2Item2, case4SourceBlock74RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart2 :
    case4RowsForBlock74Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart2Item0 (case4BoolAndTrue case4SourceBlock74KeysPart2Item1 (case4BoolAndTrue case4SourceBlock74KeysPart2Item2 (case4BoolAndTrue case4SourceBlock74KeysPart2Item3 rfl))))

theorem case4SourceBlock74RowsPart3Item0 : case4RowOk ((74,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock74KeysPart3Item0 : decide (((74,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock74RowsPart3Item1 : case4RowOk ((74,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock74KeysPart3Item1 : decide (((74,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock74RowsPart3Item2 : case4RowOk ((74,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock74KeysPart3Item2 : decide (((74,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock74RowsPart3Item3 : case4RowOk ((74,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock74KeysPart3Item3 : decide (((74,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock74RowsPart3 : case4RowsForBlock74Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part3, List.all_cons, List.all_nil, case4SourceBlock74RowsPart3Item0, case4SourceBlock74RowsPart3Item1, case4SourceBlock74RowsPart3Item2, case4SourceBlock74RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart3 :
    case4RowsForBlock74Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart3Item0 (case4BoolAndTrue case4SourceBlock74KeysPart3Item1 (case4BoolAndTrue case4SourceBlock74KeysPart3Item2 (case4BoolAndTrue case4SourceBlock74KeysPart3Item3 rfl))))

private theorem case4SourceBlock74RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry197.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry198.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry211.2))) && (((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry215.2)))) = true := by decide +kernel

theorem case4SourceBlock74RowsPart4Item0 : case4RowOk ((74,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock74KeysPart4Item0 : decide (((74,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197 (by decide))

theorem case4SourceBlock74RowsPart4Item1 : case4RowOk ((74,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock74KeysPart4Item1 : decide (((74,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198 (by decide))

theorem case4SourceBlock74RowsPart4Item2 : case4RowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock74KeysPart4Item2 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock74RowsPart4Item3 : case4RowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock74KeysPart4Item3 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock74RowsPart4 : case4RowsForBlock74Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part4, List.all_cons, List.all_nil, case4SourceBlock74RowsPart4Item0, case4SourceBlock74RowsPart4Item1, case4SourceBlock74RowsPart4Item2, case4SourceBlock74RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart4 :
    case4RowsForBlock74Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart4Item0 (case4BoolAndTrue case4SourceBlock74KeysPart4Item1 (case4BoolAndTrue case4SourceBlock74KeysPart4Item2 (case4BoolAndTrue case4SourceBlock74KeysPart4Item3 rfl))))

theorem case4SourceBlock74RowsPart5Item0 : case4RowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock74KeysPart5Item0 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock74RowsPart5Item1 : case4RowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock74KeysPart5Item1 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock74RowsPart5Item2 : case4RowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock74KeysPart5Item2 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock74RowsPart5Item3 : case4RowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock74KeysPart5Item3 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock74RowsPart5 : case4RowsForBlock74Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part5, List.all_cons, List.all_nil, case4SourceBlock74RowsPart5Item0, case4SourceBlock74RowsPart5Item1, case4SourceBlock74RowsPart5Item2, case4SourceBlock74RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart5 :
    case4RowsForBlock74Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart5Item0 (case4BoolAndTrue case4SourceBlock74KeysPart5Item1 (case4BoolAndTrue case4SourceBlock74KeysPart5Item2 (case4BoolAndTrue case4SourceBlock74KeysPart5Item3 rfl))))

private theorem case4SourceBlock74RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry228.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry234.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry217.2))) && (((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry219.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry221.2)))) = true := by decide +kernel

theorem case4SourceBlock74RowsPart6Item0 : case4RowOk ((74,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock74KeysPart6Item0 : decide (((74,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock74RowsPart6Item1 : case4RowOk ((74,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock74KeysPart6Item1 : decide (((74,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock74RowsPart6Item2 : case4RowOk ((74,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock74KeysPart6Item2 : decide (((74,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234 (by decide))

theorem case4SourceBlock74RowsPart6Item3 : case4RowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock74KeysPart6Item3 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock74RowsPart6 : case4RowsForBlock74Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part6, List.all_cons, List.all_nil, case4SourceBlock74RowsPart6Item0, case4SourceBlock74RowsPart6Item1, case4SourceBlock74RowsPart6Item2, case4SourceBlock74RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart6 :
    case4RowsForBlock74Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart6Item0 (case4BoolAndTrue case4SourceBlock74KeysPart6Item1 (case4BoolAndTrue case4SourceBlock74KeysPart6Item2 (case4BoolAndTrue case4SourceBlock74KeysPart6Item3 rfl))))

theorem case4SourceBlock74RowsPart7Item0 : case4RowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock74KeysPart7Item0 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock74RowsPart7Item1 : case4RowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock74KeysPart7Item1 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock74RowsPart7Item2 : case4RowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock74KeysPart7Item2 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock74RowsPart7Item3 : case4RowOk ((74,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock74KeysPart7Item3 : decide (((74,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock74RowsPart7 : case4RowsForBlock74Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part7, List.all_cons, List.all_nil, case4SourceBlock74RowsPart7Item0, case4SourceBlock74RowsPart7Item1, case4SourceBlock74RowsPart7Item2, case4SourceBlock74RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart7 :
    case4RowsForBlock74Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart7Item0 (case4BoolAndTrue case4SourceBlock74KeysPart7Item1 (case4BoolAndTrue case4SourceBlock74KeysPart7Item2 (case4BoolAndTrue case4SourceBlock74KeysPart7Item3 rfl))))

private theorem case4SourceBlock74RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry229.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry235.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry223.2))) && (((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry230.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry236.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry225.2)))) = true := by decide +kernel

theorem case4SourceBlock74RowsPart8Item0 : case4RowOk ((74,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock74KeysPart8Item0 : decide (((74,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock74RowsPart8Item1 : case4RowOk ((74,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock74KeysPart8Item1 : decide (((74,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235 (by decide))

theorem case4SourceBlock74RowsPart8Item2 : case4RowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock74KeysPart8Item2 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock74RowsPart8Item3 : case4RowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock74KeysPart8Item3 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock74RowsPart8 : case4RowsForBlock74Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part8, List.all_cons, List.all_nil, case4SourceBlock74RowsPart8Item0, case4SourceBlock74RowsPart8Item1, case4SourceBlock74RowsPart8Item2, case4SourceBlock74RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart8 :
    case4RowsForBlock74Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart8Item0 (case4BoolAndTrue case4SourceBlock74KeysPart8Item1 (case4BoolAndTrue case4SourceBlock74KeysPart8Item2 (case4BoolAndTrue case4SourceBlock74KeysPart8Item3 rfl))))

theorem case4SourceBlock74RowsPart9Item0 : case4RowOk ((74,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock74KeysPart9Item0 : decide (((74,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock74RowsPart9Item1 : case4RowOk ((74,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock74KeysPart9Item1 : decide (((74,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock74RowsPart9Item2 : case4RowOk ((74,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock74KeysPart9Item2 : decide (((74,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236 (by decide))

theorem case4SourceBlock74RowsPart9Item3 : case4RowOk ((74,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock74KeysPart9Item3 : decide (((74,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock74RowsPart9 : case4RowsForBlock74Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part9, List.all_cons, List.all_nil, case4SourceBlock74RowsPart9Item0, case4SourceBlock74RowsPart9Item1, case4SourceBlock74RowsPart9Item2, case4SourceBlock74RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart9 :
    case4RowsForBlock74Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart9Item0 (case4BoolAndTrue case4SourceBlock74KeysPart9Item1 (case4BoolAndTrue case4SourceBlock74KeysPart9Item2 (case4BoolAndTrue case4SourceBlock74KeysPart9Item3 rfl))))

private theorem case4SourceBlock74RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry231.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry237.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry238.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry239.2))) && (((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry240.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry226.2)) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry227.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry232.2)))) = true := by decide +kernel

theorem case4SourceBlock74RowsPart10Item0 : case4RowOk ((74,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock74KeysPart10Item0 : decide (((74,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock74RowsPart10Item1 : case4RowOk ((74,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock74KeysPart10Item1 : decide (((74,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237 (by decide))

theorem case4SourceBlock74RowsPart10Item2 : case4RowOk ((74,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock74KeysPart10Item2 : decide (((74,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238 (by decide))

theorem case4SourceBlock74RowsPart10Item3 : case4RowOk ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock74KeysPart10Item3 : decide (((74,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock74RowsPart10 : case4RowsForBlock74Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part10, List.all_cons, List.all_nil, case4SourceBlock74RowsPart10Item0, case4SourceBlock74RowsPart10Item1, case4SourceBlock74RowsPart10Item2, case4SourceBlock74RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart10 :
    case4RowsForBlock74Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart10Item0 (case4BoolAndTrue case4SourceBlock74KeysPart10Item1 (case4BoolAndTrue case4SourceBlock74KeysPart10Item2 (case4BoolAndTrue case4SourceBlock74KeysPart10Item3 rfl))))

theorem case4SourceBlock74RowsPart11Item0 : case4RowOk ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock74KeysPart11Item0 : decide (((74,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock74RowsPart11Item1 : case4RowOk ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock74KeysPart11Item1 : decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock74RowsPart11Item2 : case4RowOk ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock74KeysPart11Item2 : decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock74RowsPart11Item3 : case4RowOk ((74,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock74KeysPart11Item3 : decide (((74,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232 (by decide))

theorem case4SourceBlock74RowsPart11 : case4RowsForBlock74Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part11, List.all_cons, List.all_nil, case4SourceBlock74RowsPart11Item0, case4SourceBlock74RowsPart11Item1, case4SourceBlock74RowsPart11Item2, case4SourceBlock74RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock74KeysPart11 :
    case4RowsForBlock74Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart11Item0 (case4BoolAndTrue case4SourceBlock74KeysPart11Item1 (case4BoolAndTrue case4SourceBlock74KeysPart11Item2 (case4BoolAndTrue case4SourceBlock74KeysPart11Item3 rfl))))

private theorem case4SourceBlock74RowsPart12Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry241.2) && ((sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry233.2) && (sparseRow (case4LookupBlock case4BlockCache 74) case4BEntry242.2))) = true := by decide +kernel

theorem case4SourceBlock74RowsPart12Item0 : case4RowOk ((74,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock74RowsPart12Item0_batch).1)
theorem case4SourceBlock74KeysPart12Item0 : decide (((74,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241 (by decide))

theorem case4SourceBlock74RowsPart12Item1 : case4RowOk ((74,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart12Item0_batch).2).1)
theorem case4SourceBlock74KeysPart12Item1 : decide (((74,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233 (by decide))

theorem case4SourceBlock74RowsPart12Item2 : case4RowOk ((74,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((74,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock74RowsPart12Item0_batch).2).2)
theorem case4SourceBlock74KeysPart12Item2 : decide (((74,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((74,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242 (by decide))

theorem case4SourceBlock74RowsPart12 : case4RowsForBlock74Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock74Part12, List.all_cons, List.all_nil, case4SourceBlock74RowsPart12Item0, case4SourceBlock74RowsPart12Item1, case4SourceBlock74RowsPart12Item2, Bool.true_and]

theorem case4SourceBlock74KeysPart12 :
    case4RowsForBlock74Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((74,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((74,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock74KeysPart12Item0 (case4BoolAndTrue case4SourceBlock74KeysPart12Item1 (case4BoolAndTrue case4SourceBlock74KeysPart12Item2 rfl)))

theorem case4SourceBlock74Rows :
    case4RangeCheck case4ActualBlockRowsOK 74 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock74.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock74 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock74RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock74RowsPart0 p hp

theorem case4SourceBlock74Keys :
    case4RangeCheck case4ActualBlockKeysOK 74 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock74.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock74 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock74KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock74KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
