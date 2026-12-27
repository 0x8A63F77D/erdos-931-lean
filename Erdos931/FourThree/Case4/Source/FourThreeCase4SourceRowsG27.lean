module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock90Enum :
    case4RangeCheck case4RowBlockCheck 90 1 = true :=
  case4BoundedRows_check 90 (by decide +kernel)

private theorem case4SourceBlock90RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry155.2)))) = true := by decide +kernel

theorem case4SourceBlock90RowsPart0Item0 : case4RowOk ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock90KeysPart0Item0 : decide (((90,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock90RowsPart0Item1 : case4RowOk ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock90KeysPart0Item1 : decide (((90,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock90RowsPart0Item2 : case4RowOk ((90,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock90KeysPart0Item2 : decide (((90,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock90RowsPart0Item3 : case4RowOk ((90,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock90KeysPart0Item3 : decide (((90,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock90RowsPart0 : case4RowsForBlock90Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part0, List.all_cons, List.all_nil, case4SourceBlock90RowsPart0Item0, case4SourceBlock90RowsPart0Item1, case4SourceBlock90RowsPart0Item2, case4SourceBlock90RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock90KeysPart0 :
    case4RowsForBlock90Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart0Item0 (case4BoolAndTrue case4SourceBlock90KeysPart0Item1 (case4BoolAndTrue case4SourceBlock90KeysPart0Item2 (case4BoolAndTrue case4SourceBlock90KeysPart0Item3 rfl))))

theorem case4SourceBlock90RowsPart1Item0 : case4RowOk ((90,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock90KeysPart1Item0 : decide (((90,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock90RowsPart1Item1 : case4RowOk ((90,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock90KeysPart1Item1 : decide (((90,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock90RowsPart1Item2 : case4RowOk ((90,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock90KeysPart1Item2 : decide (((90,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock90RowsPart1Item3 : case4RowOk ((90,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock90KeysPart1Item3 : decide (((90,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155 (by decide))

theorem case4SourceBlock90RowsPart1 : case4RowsForBlock90Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part1, List.all_cons, List.all_nil, case4SourceBlock90RowsPart1Item0, case4SourceBlock90RowsPart1Item1, case4SourceBlock90RowsPart1Item2, case4SourceBlock90RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock90KeysPart1 :
    case4RowsForBlock90Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart1Item0 (case4BoolAndTrue case4SourceBlock90KeysPart1Item1 (case4BoolAndTrue case4SourceBlock90KeysPart1Item2 (case4BoolAndTrue case4SourceBlock90KeysPart1Item3 rfl))))

private theorem case4SourceBlock90RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry160.2)) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry161.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry162.2))) && (((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry163.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry164.2)) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry169.2)))) = true := by decide +kernel

theorem case4SourceBlock90RowsPart2Item0 : case4RowOk ((90,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock90KeysPart2Item0 : decide (((90,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock90RowsPart2Item1 : case4RowOk ((90,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock90KeysPart2Item1 : decide (((90,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock90RowsPart2Item2 : case4RowOk ((90,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock90KeysPart2Item2 : decide (((90,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock90RowsPart2Item3 : case4RowOk ((90,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock90KeysPart2Item3 : decide (((90,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock90RowsPart2 : case4RowsForBlock90Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part2, List.all_cons, List.all_nil, case4SourceBlock90RowsPart2Item0, case4SourceBlock90RowsPart2Item1, case4SourceBlock90RowsPart2Item2, case4SourceBlock90RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock90KeysPart2 :
    case4RowsForBlock90Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart2Item0 (case4BoolAndTrue case4SourceBlock90KeysPart2Item1 (case4BoolAndTrue case4SourceBlock90KeysPart2Item2 (case4BoolAndTrue case4SourceBlock90KeysPart2Item3 rfl))))

theorem case4SourceBlock90RowsPart3Item0 : case4RowOk ((90,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock90KeysPart3Item0 : decide (((90,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock90RowsPart3Item1 : case4RowOk ((90,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock90KeysPart3Item1 : decide (((90,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164 (by decide))

theorem case4SourceBlock90RowsPart3Item2 : case4RowOk ((90,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock90KeysPart3Item2 : decide (((90,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock90RowsPart3Item3 : case4RowOk ((90,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock90KeysPart3Item3 : decide (((90,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock90RowsPart3 : case4RowsForBlock90Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part3, List.all_cons, List.all_nil, case4SourceBlock90RowsPart3Item0, case4SourceBlock90RowsPart3Item1, case4SourceBlock90RowsPart3Item2, case4SourceBlock90RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock90KeysPart3 :
    case4RowsForBlock90Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart3Item0 (case4BoolAndTrue case4SourceBlock90KeysPart3Item1 (case4BoolAndTrue case4SourceBlock90KeysPart3Item2 (case4BoolAndTrue case4SourceBlock90KeysPart3Item3 rfl))))

private theorem case4SourceBlock90RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry171.2)) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry175.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry176.2))) && (((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry184.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry185.2)) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry186.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry190.2)))) = true := by decide +kernel

theorem case4SourceBlock90RowsPart4Item0 : case4RowOk ((90,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock90KeysPart4Item0 : decide (((90,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock90RowsPart4Item1 : case4RowOk ((90,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock90KeysPart4Item1 : decide (((90,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171 (by decide))

theorem case4SourceBlock90RowsPart4Item2 : case4RowOk ((90,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock90KeysPart4Item2 : decide (((90,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock90RowsPart4Item3 : case4RowOk ((90,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock90KeysPart4Item3 : decide (((90,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176 (by decide))

theorem case4SourceBlock90RowsPart4 : case4RowsForBlock90Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part4, List.all_cons, List.all_nil, case4SourceBlock90RowsPart4Item0, case4SourceBlock90RowsPart4Item1, case4SourceBlock90RowsPart4Item2, case4SourceBlock90RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock90KeysPart4 :
    case4RowsForBlock90Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart4Item0 (case4BoolAndTrue case4SourceBlock90KeysPart4Item1 (case4BoolAndTrue case4SourceBlock90KeysPart4Item2 (case4BoolAndTrue case4SourceBlock90KeysPart4Item3 rfl))))

theorem case4SourceBlock90RowsPart5Item0 : case4RowOk ((90,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock90KeysPart5Item0 : decide (((90,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock90RowsPart5Item1 : case4RowOk ((90,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock90KeysPart5Item1 : decide (((90,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185 (by decide))

theorem case4SourceBlock90RowsPart5Item2 : case4RowOk ((90,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock90KeysPart5Item2 : decide (((90,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186 (by decide))

theorem case4SourceBlock90RowsPart5Item3 : case4RowOk ((90,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock90KeysPart5Item3 : decide (((90,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190 (by decide))

theorem case4SourceBlock90RowsPart5 : case4RowsForBlock90Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part5, List.all_cons, List.all_nil, case4SourceBlock90RowsPart5Item0, case4SourceBlock90RowsPart5Item1, case4SourceBlock90RowsPart5Item2, case4SourceBlock90RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock90KeysPart5 :
    case4RowsForBlock90Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart5Item0 (case4BoolAndTrue case4SourceBlock90KeysPart5Item1 (case4BoolAndTrue case4SourceBlock90KeysPart5Item2 (case4BoolAndTrue case4SourceBlock90KeysPart5Item3 rfl))))

private theorem case4SourceBlock90RowsPart6Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry210.2) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry212.2))) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry213.2) && ((sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 90) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock90RowsPart6Item0 : case4RowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart6Item0_batch).1).1)
theorem case4SourceBlock90KeysPart6Item0 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock90RowsPart6Item1 : case4RowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock90KeysPart6Item1 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock90RowsPart6Item2 : case4RowOk ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock90KeysPart6Item2 : decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock90RowsPart6Item3 : case4RowOk ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart6Item0_batch).2).1)
theorem case4SourceBlock90KeysPart6Item3 : decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock90RowsPart6 : case4RowsForBlock90Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part6, List.all_cons, List.all_nil, case4SourceBlock90RowsPart6Item0, case4SourceBlock90RowsPart6Item1, case4SourceBlock90RowsPart6Item2, case4SourceBlock90RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock90KeysPart6 :
    case4RowsForBlock90Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart6Item0 (case4BoolAndTrue case4SourceBlock90KeysPart6Item1 (case4BoolAndTrue case4SourceBlock90KeysPart6Item2 (case4BoolAndTrue case4SourceBlock90KeysPart6Item3 rfl))))

theorem case4SourceBlock90RowsPart7Item0 : case4RowOk ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock90KeysPart7Item0 : decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock90RowsPart7Item1 : case4RowOk ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock90RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock90KeysPart7Item1 : decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock90RowsPart7 : case4RowsForBlock90Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock90Part7, List.all_cons, List.all_nil, case4SourceBlock90RowsPart7Item0, case4SourceBlock90RowsPart7Item1, Bool.true_and]

theorem case4SourceBlock90KeysPart7 :
    case4RowsForBlock90Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock90KeysPart7Item0 (case4BoolAndTrue case4SourceBlock90KeysPart7Item1 rfl))

theorem case4SourceBlock90Rows :
    case4RangeCheck case4ActualBlockRowsOK 90 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock90.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock90 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock90RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock90RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock90RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock90RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock90RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock90RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock90RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock90RowsPart0 p hp

theorem case4SourceBlock90Keys :
    case4RangeCheck case4ActualBlockKeysOK 90 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock90.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock90 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock90KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock90KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock90KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock90KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock90KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock90KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock90KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock90KeysPart0 p hp


theorem case4SourceBlock91Enum :
    case4RangeCheck case4RowBlockCheck 91 1 = true :=
  case4BoundedRows_check 91 (by decide +kernel)

private theorem case4SourceBlock91RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry160.2)))) = true := by decide +kernel

theorem case4SourceBlock91RowsPart0Item0 : case4RowOk ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock91KeysPart0Item0 : decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock91RowsPart0Item1 : case4RowOk ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock91KeysPart0Item1 : decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock91RowsPart0Item2 : case4RowOk ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock91KeysPart0Item2 : decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock91RowsPart0Item3 : case4RowOk ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock91KeysPart0Item3 : decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock91RowsPart0 : case4RowsForBlock91Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock91Part0, List.all_cons, List.all_nil, case4SourceBlock91RowsPart0Item0, case4SourceBlock91RowsPart0Item1, case4SourceBlock91RowsPart0Item2, case4SourceBlock91RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock91KeysPart0 :
    case4RowsForBlock91Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock91KeysPart0Item0 (case4BoolAndTrue case4SourceBlock91KeysPart0Item1 (case4BoolAndTrue case4SourceBlock91KeysPart0Item2 (case4BoolAndTrue case4SourceBlock91KeysPart0Item3 rfl))))

theorem case4SourceBlock91RowsPart1Item0 : case4RowOk ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock91KeysPart1Item0 : decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock91RowsPart1Item1 : case4RowOk ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock91KeysPart1Item1 : decide (((91,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock91RowsPart1Item2 : case4RowOk ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock91KeysPart1Item2 : decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock91RowsPart1Item3 : case4RowOk ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock91KeysPart1Item3 : decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock91RowsPart1 : case4RowsForBlock91Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock91Part1, List.all_cons, List.all_nil, case4SourceBlock91RowsPart1Item0, case4SourceBlock91RowsPart1Item1, case4SourceBlock91RowsPart1Item2, case4SourceBlock91RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock91KeysPart1 :
    case4RowsForBlock91Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock91KeysPart1Item0 (case4BoolAndTrue case4SourceBlock91KeysPart1Item1 (case4BoolAndTrue case4SourceBlock91KeysPart1Item2 (case4BoolAndTrue case4SourceBlock91KeysPart1Item3 rfl))))

private theorem case4SourceBlock91RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry161.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry162.2)) && ((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry169.2))) && (((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry213.2)))) = true := by decide +kernel

theorem case4SourceBlock91RowsPart2Item0 : case4RowOk ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock91KeysPart2Item0 : decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock91RowsPart2Item1 : case4RowOk ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock91KeysPart2Item1 : decide (((91,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock91RowsPart2Item2 : case4RowOk ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock91KeysPart2Item2 : decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock91RowsPart2Item3 : case4RowOk ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock91KeysPart2Item3 : decide (((91,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock91RowsPart2 : case4RowsForBlock91Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock91Part2, List.all_cons, List.all_nil, case4SourceBlock91RowsPart2Item0, case4SourceBlock91RowsPart2Item1, case4SourceBlock91RowsPart2Item2, case4SourceBlock91RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock91KeysPart2 :
    case4RowsForBlock91Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock91KeysPart2Item0 (case4BoolAndTrue case4SourceBlock91KeysPart2Item1 (case4BoolAndTrue case4SourceBlock91KeysPart2Item2 (case4BoolAndTrue case4SourceBlock91KeysPart2Item3 rfl))))

theorem case4SourceBlock91RowsPart3Item0 : case4RowOk ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock91KeysPart3Item0 : decide (((91,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock91RowsPart3Item1 : case4RowOk ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock91KeysPart3Item1 : decide (((91,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock91RowsPart3Item2 : case4RowOk ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock91KeysPart3Item2 : decide (((91,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock91RowsPart3Item3 : case4RowOk ((91,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock91KeysPart3Item3 : decide (((91,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock91RowsPart3 : case4RowsForBlock91Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock91Part3, List.all_cons, List.all_nil, case4SourceBlock91RowsPart3Item0, case4SourceBlock91RowsPart3Item1, case4SourceBlock91RowsPart3Item2, case4SourceBlock91RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock91KeysPart3 :
    case4RowsForBlock91Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock91KeysPart3Item0 (case4BoolAndTrue case4SourceBlock91KeysPart3Item1 (case4BoolAndTrue case4SourceBlock91KeysPart3Item2 (case4BoolAndTrue case4SourceBlock91KeysPart3Item3 rfl))))

private theorem case4SourceBlock91RowsPart4Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry218.2) && ((sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 91) case4BEntry222.2)))) = true := by decide +kernel

theorem case4SourceBlock91RowsPart4Item0 : case4RowOk ((91,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart4Item0_batch).1).1)
theorem case4SourceBlock91KeysPart4Item0 : decide (((91,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock91RowsPart4Item1 : case4RowOk ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart4Item0_batch).1).2)
theorem case4SourceBlock91KeysPart4Item1 : decide (((91,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock91RowsPart4Item2 : case4RowOk ((91,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart4Item0_batch).2).1)
theorem case4SourceBlock91KeysPart4Item2 : decide (((91,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock91RowsPart4Item3 : case4RowOk ((91,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock91KeysPart4Item3 : decide (((91,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock91RowsPart4 : case4RowsForBlock91Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock91Part4, List.all_cons, List.all_nil, case4SourceBlock91RowsPart4Item0, case4SourceBlock91RowsPart4Item1, case4SourceBlock91RowsPart4Item2, case4SourceBlock91RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock91KeysPart4 :
    case4RowsForBlock91Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock91KeysPart4Item0 (case4BoolAndTrue case4SourceBlock91KeysPart4Item1 (case4BoolAndTrue case4SourceBlock91KeysPart4Item2 (case4BoolAndTrue case4SourceBlock91KeysPart4Item3 rfl))))

theorem case4SourceBlock91RowsPart5Item0 : case4RowOk ((91,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((91,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock91RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock91KeysPart5Item0 : decide (((91,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((91,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock91RowsPart5 : case4RowsForBlock91Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock91Part5, List.all_cons, List.all_nil, case4SourceBlock91RowsPart5Item0, Bool.true_and]

theorem case4SourceBlock91KeysPart5 :
    case4RowsForBlock91Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock91KeysPart5Item0 rfl)

theorem case4SourceBlock91Rows :
    case4RangeCheck case4ActualBlockRowsOK 91 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock91.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock91 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock91RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock91RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock91RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock91RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock91RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock91RowsPart0 p hp

theorem case4SourceBlock91Keys :
    case4RangeCheck case4ActualBlockKeysOK 91 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock91.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock91 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock91KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock91KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock91KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock91KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock91KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock91KeysPart0 p hp


theorem case4SourceBlock92Enum :
    case4RangeCheck case4RowBlockCheck 92 1 = true :=
  case4BoundedRows_check 92 (by decide +kernel)

private theorem case4SourceBlock92RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry160.2)) && ((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry211.2)))) = true := by decide +kernel

theorem case4SourceBlock92RowsPart0Item0 : case4RowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock92KeysPart0Item0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock92RowsPart0Item1 : case4RowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock92KeysPart0Item1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock92RowsPart0Item2 : case4RowOk ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock92KeysPart0Item2 : decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock92RowsPart0Item3 : case4RowOk ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock92KeysPart0Item3 : decide (((92,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock92RowsPart0 : case4RowsForBlock92Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock92Part0, List.all_cons, List.all_nil, case4SourceBlock92RowsPart0Item0, case4SourceBlock92RowsPart0Item1, case4SourceBlock92RowsPart0Item2, case4SourceBlock92RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock92KeysPart0 :
    case4RowsForBlock92Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock92KeysPart0Item0 (case4BoolAndTrue case4SourceBlock92KeysPart0Item1 (case4BoolAndTrue case4SourceBlock92KeysPart0Item2 (case4BoolAndTrue case4SourceBlock92KeysPart0Item3 rfl))))

theorem case4SourceBlock92RowsPart1Item0 : case4RowOk ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock92KeysPart1Item0 : decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock92RowsPart1Item1 : case4RowOk ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock92KeysPart1Item1 : decide (((92,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock92RowsPart1Item2 : case4RowOk ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock92KeysPart1Item2 : decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock92RowsPart1Item3 : case4RowOk ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock92KeysPart1Item3 : decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock92RowsPart1 : case4RowsForBlock92Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock92Part1, List.all_cons, List.all_nil, case4SourceBlock92RowsPart1Item0, case4SourceBlock92RowsPart1Item1, case4SourceBlock92RowsPart1Item2, case4SourceBlock92RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock92KeysPart1 :
    case4RowsForBlock92Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock92KeysPart1Item0 (case4BoolAndTrue case4SourceBlock92KeysPart1Item1 (case4BoolAndTrue case4SourceBlock92KeysPart1Item2 (case4BoolAndTrue case4SourceBlock92KeysPart1Item3 rfl))))

private theorem case4SourceBlock92RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry215.2))) && (((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry218.2)) && ((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry220.2)))) = true := by decide +kernel

theorem case4SourceBlock92RowsPart2Item0 : case4RowOk ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock92KeysPart2Item0 : decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock92RowsPart2Item1 : case4RowOk ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock92KeysPart2Item1 : decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock92RowsPart2Item2 : case4RowOk ((92,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock92KeysPart2Item2 : decide (((92,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock92RowsPart2Item3 : case4RowOk ((92,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock92KeysPart2Item3 : decide (((92,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock92RowsPart2 : case4RowsForBlock92Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock92Part2, List.all_cons, List.all_nil, case4SourceBlock92RowsPart2Item0, case4SourceBlock92RowsPart2Item1, case4SourceBlock92RowsPart2Item2, case4SourceBlock92RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock92KeysPart2 :
    case4RowsForBlock92Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock92KeysPart2Item0 (case4BoolAndTrue case4SourceBlock92KeysPart2Item1 (case4BoolAndTrue case4SourceBlock92KeysPart2Item2 (case4BoolAndTrue case4SourceBlock92KeysPart2Item3 rfl))))

theorem case4SourceBlock92RowsPart3Item0 : case4RowOk ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock92KeysPart3Item0 : decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock92RowsPart3Item1 : case4RowOk ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock92KeysPart3Item1 : decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock92RowsPart3Item2 : case4RowOk ((92,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock92KeysPart3Item2 : decide (((92,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock92RowsPart3Item3 : case4RowOk ((92,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock92RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock92KeysPart3Item3 : decide (((92,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock92RowsPart3 : case4RowsForBlock92Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock92Part3, List.all_cons, List.all_nil, case4SourceBlock92RowsPart3Item0, case4SourceBlock92RowsPart3Item1, case4SourceBlock92RowsPart3Item2, case4SourceBlock92RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock92KeysPart3 :
    case4RowsForBlock92Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock92KeysPart3Item0 (case4BoolAndTrue case4SourceBlock92KeysPart3Item1 (case4BoolAndTrue case4SourceBlock92KeysPart3Item2 (case4BoolAndTrue case4SourceBlock92KeysPart3Item3 rfl))))

private theorem case4SourceBlock92RowsPart4Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 92) case4BEntry223.2)) = true := by decide +kernel

theorem case4SourceBlock92RowsPart4Item0 : case4RowOk ((92,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock92RowsPart4Item0_batch).1)
theorem case4SourceBlock92KeysPart4Item0 : decide (((92,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock92RowsPart4Item1 : case4RowOk ((92,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((92,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock92RowsPart4Item0_batch).2)
theorem case4SourceBlock92KeysPart4Item1 : decide (((92,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((92,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock92RowsPart4 : case4RowsForBlock92Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock92Part4, List.all_cons, List.all_nil, case4SourceBlock92RowsPart4Item0, case4SourceBlock92RowsPart4Item1, Bool.true_and]

theorem case4SourceBlock92KeysPart4 :
    case4RowsForBlock92Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock92KeysPart4Item0 (case4BoolAndTrue case4SourceBlock92KeysPart4Item1 rfl))

theorem case4SourceBlock92Rows :
    case4RangeCheck case4ActualBlockRowsOK 92 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock92.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock92 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock92RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock92RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock92RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock92RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock92RowsPart0 p hp

theorem case4SourceBlock92Keys :
    case4RangeCheck case4ActualBlockKeysOK 92 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock92.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock92 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock92KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock92KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock92KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock92KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock92KeysPart0 p hp


theorem case4SourceBlock93Enum :
    case4RangeCheck case4RowBlockCheck 93 1 = true :=
  case4BoundedRows_check 93 (by decide +kernel)

private theorem case4SourceBlock93RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry211.2))) && (((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry215.2)))) = true := by decide +kernel

theorem case4SourceBlock93RowsPart0Item0 : case4RowOk ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock93KeysPart0Item0 : decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock93RowsPart0Item1 : case4RowOk ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock93KeysPart0Item1 : decide (((93,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock93RowsPart0Item2 : case4RowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock93KeysPart0Item2 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock93RowsPart0Item3 : case4RowOk ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock93KeysPart0Item3 : decide (((93,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock93RowsPart0 : case4RowsForBlock93Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock93Part0, List.all_cons, List.all_nil, case4SourceBlock93RowsPart0Item0, case4SourceBlock93RowsPart0Item1, case4SourceBlock93RowsPart0Item2, case4SourceBlock93RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock93KeysPart0 :
    case4RowsForBlock93Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock93KeysPart0Item0 (case4BoolAndTrue case4SourceBlock93KeysPart0Item1 (case4BoolAndTrue case4SourceBlock93KeysPart0Item2 (case4BoolAndTrue case4SourceBlock93KeysPart0Item3 rfl))))

theorem case4SourceBlock93RowsPart1Item0 : case4RowOk ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock93KeysPart1Item0 : decide (((93,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock93RowsPart1Item1 : case4RowOk ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock93KeysPart1Item1 : decide (((93,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock93RowsPart1Item2 : case4RowOk ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock93KeysPart1Item2 : decide (((93,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock93RowsPart1Item3 : case4RowOk ((93,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock93KeysPart1Item3 : decide (((93,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock93RowsPart1 : case4RowsForBlock93Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock93Part1, List.all_cons, List.all_nil, case4SourceBlock93RowsPart1Item0, case4SourceBlock93RowsPart1Item1, case4SourceBlock93RowsPart1Item2, case4SourceBlock93RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock93KeysPart1 :
    case4RowsForBlock93Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock93KeysPart1Item0 (case4BoolAndTrue case4SourceBlock93KeysPart1Item1 (case4BoolAndTrue case4SourceBlock93KeysPart1Item2 (case4BoolAndTrue case4SourceBlock93KeysPart1Item3 rfl))))

private theorem case4SourceBlock93RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry219.2))) && (((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry221.2)) && ((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry223.2)))) = true := by decide +kernel

theorem case4SourceBlock93RowsPart2Item0 : case4RowOk ((93,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock93KeysPart2Item0 : decide (((93,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock93RowsPart2Item1 : case4RowOk ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock93KeysPart2Item1 : decide (((93,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock93RowsPart2Item2 : case4RowOk ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock93KeysPart2Item2 : decide (((93,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock93RowsPart2Item3 : case4RowOk ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock93KeysPart2Item3 : decide (((93,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock93RowsPart2 : case4RowsForBlock93Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock93Part2, List.all_cons, List.all_nil, case4SourceBlock93RowsPart2Item0, case4SourceBlock93RowsPart2Item1, case4SourceBlock93RowsPart2Item2, case4SourceBlock93RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock93KeysPart2 :
    case4RowsForBlock93Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock93KeysPart2Item0 (case4BoolAndTrue case4SourceBlock93KeysPart2Item1 (case4BoolAndTrue case4SourceBlock93KeysPart2Item2 (case4BoolAndTrue case4SourceBlock93KeysPart2Item3 rfl))))

theorem case4SourceBlock93RowsPart3Item0 : case4RowOk ((93,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock93KeysPart3Item0 : decide (((93,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock93RowsPart3Item1 : case4RowOk ((93,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock93KeysPart3Item1 : decide (((93,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock93RowsPart3Item2 : case4RowOk ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock93KeysPart3Item2 : decide (((93,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock93RowsPart3Item3 : case4RowOk ((93,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock93KeysPart3Item3 : decide (((93,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock93RowsPart3 : case4RowsForBlock93Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock93Part3, List.all_cons, List.all_nil, case4SourceBlock93RowsPart3Item0, case4SourceBlock93RowsPart3Item1, case4SourceBlock93RowsPart3Item2, case4SourceBlock93RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock93KeysPart3 :
    case4RowsForBlock93Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock93KeysPart3Item0 (case4BoolAndTrue case4SourceBlock93KeysPart3Item1 (case4BoolAndTrue case4SourceBlock93KeysPart3Item2 (case4BoolAndTrue case4SourceBlock93KeysPart3Item3 rfl))))

private theorem case4SourceBlock93RowsPart4Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry224.2) && ((sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry225.2) && (sparseRow (case4LookupBlock case4BlockCache 93) case4BEntry239.2))) = true := by decide +kernel

theorem case4SourceBlock93RowsPart4Item0 : case4RowOk ((93,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock93RowsPart4Item0_batch).1)
theorem case4SourceBlock93KeysPart4Item0 : decide (((93,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock93RowsPart4Item1 : case4RowOk ((93,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart4Item0_batch).2).1)
theorem case4SourceBlock93KeysPart4Item1 : decide (((93,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock93RowsPart4Item2 : case4RowOk ((93,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((93,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock93RowsPart4Item0_batch).2).2)
theorem case4SourceBlock93KeysPart4Item2 : decide (((93,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((93,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock93RowsPart4 : case4RowsForBlock93Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock93Part4, List.all_cons, List.all_nil, case4SourceBlock93RowsPart4Item0, case4SourceBlock93RowsPart4Item1, case4SourceBlock93RowsPart4Item2, Bool.true_and]

theorem case4SourceBlock93KeysPart4 :
    case4RowsForBlock93Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((93,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock93KeysPart4Item0 (case4BoolAndTrue case4SourceBlock93KeysPart4Item1 (case4BoolAndTrue case4SourceBlock93KeysPart4Item2 rfl)))

theorem case4SourceBlock93Rows :
    case4RangeCheck case4ActualBlockRowsOK 93 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock93.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock93 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock93RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock93RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock93RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock93RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock93RowsPart0 p hp

theorem case4SourceBlock93Keys :
    case4RangeCheck case4ActualBlockKeysOK 93 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock93.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock93 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock93KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock93KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock93KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock93KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock93KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
