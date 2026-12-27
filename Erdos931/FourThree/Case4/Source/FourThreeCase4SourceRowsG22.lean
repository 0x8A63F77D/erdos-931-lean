module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock80Enum :
    case4RangeCheck case4RowBlockCheck 80 1 = true :=
  case4BoundedRows_check 80 (by decide +kernel)

private theorem case4SourceBlock80RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry160.2)))) = true := by decide +kernel

theorem case4SourceBlock80RowsPart0Item0 : case4RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock80KeysPart0Item0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock80RowsPart0Item1 : case4RowOk ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock80KeysPart0Item1 : decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock80RowsPart0Item2 : case4RowOk ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock80KeysPart0Item2 : decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock80RowsPart0Item3 : case4RowOk ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock80KeysPart0Item3 : decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock80RowsPart0 : case4RowsForBlock80Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part0, List.all_cons, List.all_nil, case4SourceBlock80RowsPart0Item0, case4SourceBlock80RowsPart0Item1, case4SourceBlock80RowsPart0Item2, case4SourceBlock80RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart0 :
    case4RowsForBlock80Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart0Item0 (case4BoolAndTrue case4SourceBlock80KeysPart0Item1 (case4BoolAndTrue case4SourceBlock80KeysPart0Item2 (case4BoolAndTrue case4SourceBlock80KeysPart0Item3 rfl))))

theorem case4SourceBlock80RowsPart1Item0 : case4RowOk ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock80KeysPart1Item0 : decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock80RowsPart1Item1 : case4RowOk ((80,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock80KeysPart1Item1 : decide (((80,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock80RowsPart1Item2 : case4RowOk ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock80KeysPart1Item2 : decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock80RowsPart1Item3 : case4RowOk ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock80KeysPart1Item3 : decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock80RowsPart1 : case4RowsForBlock80Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part1, List.all_cons, List.all_nil, case4SourceBlock80RowsPart1Item0, case4SourceBlock80RowsPart1Item1, case4SourceBlock80RowsPart1Item2, case4SourceBlock80RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart1 :
    case4RowsForBlock80Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart1Item0 (case4BoolAndTrue case4SourceBlock80KeysPart1Item1 (case4BoolAndTrue case4SourceBlock80KeysPart1Item2 (case4BoolAndTrue case4SourceBlock80KeysPart1Item3 rfl))))

private theorem case4SourceBlock80RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry161.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry162.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry169.2))) && (((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry213.2)))) = true := by decide +kernel

theorem case4SourceBlock80RowsPart2Item0 : case4RowOk ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock80KeysPart2Item0 : decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock80RowsPart2Item1 : case4RowOk ((80,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock80KeysPart2Item1 : decide (((80,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock80RowsPart2Item2 : case4RowOk ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock80KeysPart2Item2 : decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock80RowsPart2Item3 : case4RowOk ((80,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock80KeysPart2Item3 : decide (((80,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock80RowsPart2 : case4RowsForBlock80Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part2, List.all_cons, List.all_nil, case4SourceBlock80RowsPart2Item0, case4SourceBlock80RowsPart2Item1, case4SourceBlock80RowsPart2Item2, case4SourceBlock80RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart2 :
    case4RowsForBlock80Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart2Item0 (case4BoolAndTrue case4SourceBlock80KeysPart2Item1 (case4BoolAndTrue case4SourceBlock80KeysPart2Item2 (case4BoolAndTrue case4SourceBlock80KeysPart2Item3 rfl))))

theorem case4SourceBlock80RowsPart3Item0 : case4RowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock80KeysPart3Item0 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock80RowsPart3Item1 : case4RowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock80KeysPart3Item1 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock80RowsPart3Item2 : case4RowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock80KeysPart3Item2 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock80RowsPart3Item3 : case4RowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock80KeysPart3Item3 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock80RowsPart3 : case4RowsForBlock80Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part3, List.all_cons, List.all_nil, case4SourceBlock80RowsPart3Item0, case4SourceBlock80RowsPart3Item1, case4SourceBlock80RowsPart3Item2, case4SourceBlock80RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart3 :
    case4RowsForBlock80Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart3Item0 (case4BoolAndTrue case4SourceBlock80KeysPart3Item1 (case4BoolAndTrue case4SourceBlock80KeysPart3Item2 (case4BoolAndTrue case4SourceBlock80KeysPart3Item3 rfl))))

private theorem case4SourceBlock80RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry228.2))) && (((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry218.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry220.2)))) = true := by decide +kernel

theorem case4SourceBlock80RowsPart4Item0 : case4RowOk ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock80KeysPart4Item0 : decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock80RowsPart4Item1 : case4RowOk ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock80KeysPart4Item1 : decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock80RowsPart4Item2 : case4RowOk ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock80KeysPart4Item2 : decide (((80,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock80RowsPart4Item3 : case4RowOk ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock80KeysPart4Item3 : decide (((80,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock80RowsPart4 : case4RowsForBlock80Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part4, List.all_cons, List.all_nil, case4SourceBlock80RowsPart4Item0, case4SourceBlock80RowsPart4Item1, case4SourceBlock80RowsPart4Item2, case4SourceBlock80RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart4 :
    case4RowsForBlock80Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart4Item0 (case4BoolAndTrue case4SourceBlock80KeysPart4Item1 (case4BoolAndTrue case4SourceBlock80KeysPart4Item2 (case4BoolAndTrue case4SourceBlock80KeysPart4Item3 rfl))))

theorem case4SourceBlock80RowsPart5Item0 : case4RowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock80KeysPart5Item0 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock80RowsPart5Item1 : case4RowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock80KeysPart5Item1 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock80RowsPart5Item2 : case4RowOk ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock80KeysPart5Item2 : decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock80RowsPart5Item3 : case4RowOk ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock80KeysPart5Item3 : decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock80RowsPart5 : case4RowsForBlock80Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part5, List.all_cons, List.all_nil, case4SourceBlock80RowsPart5Item0, case4SourceBlock80RowsPart5Item1, case4SourceBlock80RowsPart5Item2, case4SourceBlock80RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart5 :
    case4RowsForBlock80Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart5Item0 (case4BoolAndTrue case4SourceBlock80KeysPart5Item1 (case4BoolAndTrue case4SourceBlock80KeysPart5Item2 (case4BoolAndTrue case4SourceBlock80KeysPart5Item3 rfl))))

private theorem case4SourceBlock80RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry221.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry229.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry223.2))) && (((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry230.2)) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry225.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry231.2)))) = true := by decide +kernel

theorem case4SourceBlock80RowsPart6Item0 : case4RowOk ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock80KeysPart6Item0 : decide (((80,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock80RowsPart6Item1 : case4RowOk ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock80KeysPart6Item1 : decide (((80,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock80RowsPart6Item2 : case4RowOk ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock80KeysPart6Item2 : decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock80RowsPart6Item3 : case4RowOk ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock80KeysPart6Item3 : decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock80RowsPart6 : case4RowsForBlock80Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part6, List.all_cons, List.all_nil, case4SourceBlock80RowsPart6Item0, case4SourceBlock80RowsPart6Item1, case4SourceBlock80RowsPart6Item2, case4SourceBlock80RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart6 :
    case4RowsForBlock80Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart6Item0 (case4BoolAndTrue case4SourceBlock80KeysPart6Item1 (case4BoolAndTrue case4SourceBlock80KeysPart6Item2 (case4BoolAndTrue case4SourceBlock80KeysPart6Item3 rfl))))

theorem case4SourceBlock80RowsPart7Item0 : case4RowOk ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock80KeysPart7Item0 : decide (((80,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock80RowsPart7Item1 : case4RowOk ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock80KeysPart7Item1 : decide (((80,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock80RowsPart7Item2 : case4RowOk ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock80KeysPart7Item2 : decide (((80,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock80RowsPart7Item3 : case4RowOk ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock80KeysPart7Item3 : decide (((80,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock80RowsPart7 : case4RowsForBlock80Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part7, List.all_cons, List.all_nil, case4SourceBlock80RowsPart7Item0, case4SourceBlock80RowsPart7Item1, case4SourceBlock80RowsPart7Item2, case4SourceBlock80RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock80KeysPart7 :
    case4RowsForBlock80Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart7Item0 (case4BoolAndTrue case4SourceBlock80KeysPart7Item1 (case4BoolAndTrue case4SourceBlock80KeysPart7Item2 (case4BoolAndTrue case4SourceBlock80KeysPart7Item3 rfl))))

private theorem case4SourceBlock80RowsPart8Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry239.2) && ((sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry226.2) && (sparseRow (case4LookupBlock case4BlockCache 80) case4BEntry227.2))) = true := by decide +kernel

theorem case4SourceBlock80RowsPart8Item0 : case4RowOk ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock80RowsPart8Item0_batch).1)
theorem case4SourceBlock80KeysPart8Item0 : decide (((80,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock80RowsPart8Item1 : case4RowOk ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart8Item0_batch).2).1)
theorem case4SourceBlock80KeysPart8Item1 : decide (((80,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock80RowsPart8Item2 : case4RowOk ((80,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((80,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock80RowsPart8Item0_batch).2).2)
theorem case4SourceBlock80KeysPart8Item2 : decide (((80,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((80,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock80RowsPart8 : case4RowsForBlock80Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock80Part8, List.all_cons, List.all_nil, case4SourceBlock80RowsPart8Item0, case4SourceBlock80RowsPart8Item1, case4SourceBlock80RowsPart8Item2, Bool.true_and]

theorem case4SourceBlock80KeysPart8 :
    case4RowsForBlock80Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((80,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock80KeysPart8Item0 (case4BoolAndTrue case4SourceBlock80KeysPart8Item1 (case4BoolAndTrue case4SourceBlock80KeysPart8Item2 rfl)))

theorem case4SourceBlock80Rows :
    case4RangeCheck case4ActualBlockRowsOK 80 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock80.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock80RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock80RowsPart0 p hp

theorem case4SourceBlock80Keys :
    case4RangeCheck case4ActualBlockKeysOK 80 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock80.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock80KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock80KeysPart0 p hp


theorem case4SourceBlock81Enum :
    case4RangeCheck case4RowBlockCheck 81 1 = true :=
  case4BoundedRows_check 81 (by decide +kernel)

private theorem case4SourceBlock81RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry160.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry211.2)))) = true := by decide +kernel

theorem case4SourceBlock81RowsPart0Item0 : case4RowOk ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock81KeysPart0Item0 : decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock81RowsPart0Item1 : case4RowOk ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock81KeysPart0Item1 : decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock81RowsPart0Item2 : case4RowOk ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock81KeysPart0Item2 : decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock81RowsPart0Item3 : case4RowOk ((81,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock81KeysPart0Item3 : decide (((81,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock81RowsPart0 : case4RowsForBlock81Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part0, List.all_cons, List.all_nil, case4SourceBlock81RowsPart0Item0, case4SourceBlock81RowsPart0Item1, case4SourceBlock81RowsPart0Item2, case4SourceBlock81RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart0 :
    case4RowsForBlock81Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart0Item0 (case4BoolAndTrue case4SourceBlock81KeysPart0Item1 (case4BoolAndTrue case4SourceBlock81KeysPart0Item2 (case4BoolAndTrue case4SourceBlock81KeysPart0Item3 rfl))))

theorem case4SourceBlock81RowsPart1Item0 : case4RowOk ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock81KeysPart1Item0 : decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock81RowsPart1Item1 : case4RowOk ((81,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock81KeysPart1Item1 : decide (((81,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock81RowsPart1Item2 : case4RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock81KeysPart1Item2 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock81RowsPart1Item3 : case4RowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock81KeysPart1Item3 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock81RowsPart1 : case4RowsForBlock81Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part1, List.all_cons, List.all_nil, case4SourceBlock81RowsPart1Item0, case4SourceBlock81RowsPart1Item1, case4SourceBlock81RowsPart1Item2, case4SourceBlock81RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart1 :
    case4RowsForBlock81Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart1Item0 (case4BoolAndTrue case4SourceBlock81KeysPart1Item1 (case4BoolAndTrue case4SourceBlock81KeysPart1Item2 (case4BoolAndTrue case4SourceBlock81KeysPart1Item3 rfl))))

private theorem case4SourceBlock81RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry215.2))) && (((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry228.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry234.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry217.2)))) = true := by decide +kernel

theorem case4SourceBlock81RowsPart2Item0 : case4RowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock81KeysPart2Item0 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock81RowsPart2Item1 : case4RowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock81KeysPart2Item1 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock81RowsPart2Item2 : case4RowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock81KeysPart2Item2 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock81RowsPart2Item3 : case4RowOk ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock81KeysPart2Item3 : decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock81RowsPart2 : case4RowsForBlock81Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part2, List.all_cons, List.all_nil, case4SourceBlock81RowsPart2Item0, case4SourceBlock81RowsPart2Item1, case4SourceBlock81RowsPart2Item2, case4SourceBlock81RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart2 :
    case4RowsForBlock81Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart2Item0 (case4BoolAndTrue case4SourceBlock81KeysPart2Item1 (case4BoolAndTrue case4SourceBlock81KeysPart2Item2 (case4BoolAndTrue case4SourceBlock81KeysPart2Item3 rfl))))

theorem case4SourceBlock81RowsPart3Item0 : case4RowOk ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock81KeysPart3Item0 : decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock81RowsPart3Item1 : case4RowOk ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock81KeysPart3Item1 : decide (((81,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock81RowsPart3Item2 : case4RowOk ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock81KeysPart3Item2 : decide (((81,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234 (by decide))

theorem case4SourceBlock81RowsPart3Item3 : case4RowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock81KeysPart3Item3 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock81RowsPart3 : case4RowsForBlock81Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part3, List.all_cons, List.all_nil, case4SourceBlock81RowsPart3Item0, case4SourceBlock81RowsPart3Item1, case4SourceBlock81RowsPart3Item2, case4SourceBlock81RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart3 :
    case4RowsForBlock81Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart3Item0 (case4BoolAndTrue case4SourceBlock81KeysPart3Item1 (case4BoolAndTrue case4SourceBlock81KeysPart3Item2 (case4BoolAndTrue case4SourceBlock81KeysPart3Item3 rfl))))

private theorem case4SourceBlock81RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry219.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry221.2))) && (((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry229.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry235.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry223.2)))) = true := by decide +kernel

theorem case4SourceBlock81RowsPart4Item0 : case4RowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock81KeysPart4Item0 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock81RowsPart4Item1 : case4RowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock81KeysPart4Item1 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock81RowsPart4Item2 : case4RowOk ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock81KeysPart4Item2 : decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock81RowsPart4Item3 : case4RowOk ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock81KeysPart4Item3 : decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock81RowsPart4 : case4RowsForBlock81Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part4, List.all_cons, List.all_nil, case4SourceBlock81RowsPart4Item0, case4SourceBlock81RowsPart4Item1, case4SourceBlock81RowsPart4Item2, case4SourceBlock81RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart4 :
    case4RowsForBlock81Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart4Item0 (case4BoolAndTrue case4SourceBlock81KeysPart4Item1 (case4BoolAndTrue case4SourceBlock81KeysPart4Item2 (case4BoolAndTrue case4SourceBlock81KeysPart4Item3 rfl))))

theorem case4SourceBlock81RowsPart5Item0 : case4RowOk ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock81KeysPart5Item0 : decide (((81,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock81RowsPart5Item1 : case4RowOk ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock81KeysPart5Item1 : decide (((81,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235 (by decide))

theorem case4SourceBlock81RowsPart5Item2 : case4RowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock81KeysPart5Item2 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock81RowsPart5Item3 : case4RowOk ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock81KeysPart5Item3 : decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock81RowsPart5 : case4RowsForBlock81Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part5, List.all_cons, List.all_nil, case4SourceBlock81RowsPart5Item0, case4SourceBlock81RowsPart5Item1, case4SourceBlock81RowsPart5Item2, case4SourceBlock81RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart5 :
    case4RowsForBlock81Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart5Item0 (case4BoolAndTrue case4SourceBlock81KeysPart5Item1 (case4BoolAndTrue case4SourceBlock81KeysPart5Item2 (case4BoolAndTrue case4SourceBlock81KeysPart5Item3 rfl))))

private theorem case4SourceBlock81RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry230.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry236.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry225.2))) && (((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry231.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry237.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry238.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry239.2)))) = true := by decide +kernel

theorem case4SourceBlock81RowsPart6Item0 : case4RowOk ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock81KeysPart6Item0 : decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock81RowsPart6Item1 : case4RowOk ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock81KeysPart6Item1 : decide (((81,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock81RowsPart6Item2 : case4RowOk ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock81KeysPart6Item2 : decide (((81,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236 (by decide))

theorem case4SourceBlock81RowsPart6Item3 : case4RowOk ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock81KeysPart6Item3 : decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock81RowsPart6 : case4RowsForBlock81Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part6, List.all_cons, List.all_nil, case4SourceBlock81RowsPart6Item0, case4SourceBlock81RowsPart6Item1, case4SourceBlock81RowsPart6Item2, case4SourceBlock81RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart6 :
    case4RowsForBlock81Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart6Item0 (case4BoolAndTrue case4SourceBlock81KeysPart6Item1 (case4BoolAndTrue case4SourceBlock81KeysPart6Item2 (case4BoolAndTrue case4SourceBlock81KeysPart6Item3 rfl))))

theorem case4SourceBlock81RowsPart7Item0 : case4RowOk ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock81KeysPart7Item0 : decide (((81,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock81RowsPart7Item1 : case4RowOk ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock81KeysPart7Item1 : decide (((81,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237 (by decide))

theorem case4SourceBlock81RowsPart7Item2 : case4RowOk ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock81KeysPart7Item2 : decide (((81,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238 (by decide))

theorem case4SourceBlock81RowsPart7Item3 : case4RowOk ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock81KeysPart7Item3 : decide (((81,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock81RowsPart7 : case4RowsForBlock81Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part7, List.all_cons, List.all_nil, case4SourceBlock81RowsPart7Item0, case4SourceBlock81RowsPart7Item1, case4SourceBlock81RowsPart7Item2, case4SourceBlock81RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart7 :
    case4RowsForBlock81Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart7Item0 (case4BoolAndTrue case4SourceBlock81KeysPart7Item1 (case4BoolAndTrue case4SourceBlock81KeysPart7Item2 (case4BoolAndTrue case4SourceBlock81KeysPart7Item3 rfl))))

private theorem case4SourceBlock81RowsPart8Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry240.2) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry248.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry250.2))) && (((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry226.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry227.2)) && ((sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry232.2) && (sparseRow (case4LookupBlock case4BlockCache 81) case4BEntry233.2)))) = true := by decide +kernel

theorem case4SourceBlock81RowsPart8Item0 : case4RowOk ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart8Item0_batch).1).1)
theorem case4SourceBlock81KeysPart8Item0 : decide (((81,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock81RowsPart8Item1 : case4RowOk ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock81KeysPart8Item1 : decide (((81,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock81RowsPart8Item2 : case4RowOk ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock81KeysPart8Item2 : decide (((81,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock81RowsPart8Item3 : case4RowOk ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock81KeysPart8Item3 : decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock81RowsPart8 : case4RowsForBlock81Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part8, List.all_cons, List.all_nil, case4SourceBlock81RowsPart8Item0, case4SourceBlock81RowsPart8Item1, case4SourceBlock81RowsPart8Item2, case4SourceBlock81RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock81KeysPart8 :
    case4RowsForBlock81Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart8Item0 (case4BoolAndTrue case4SourceBlock81KeysPart8Item1 (case4BoolAndTrue case4SourceBlock81KeysPart8Item2 (case4BoolAndTrue case4SourceBlock81KeysPart8Item3 rfl))))

theorem case4SourceBlock81RowsPart9Item0 : case4RowOk ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock81KeysPart9Item0 : decide (((81,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock81RowsPart9Item1 : case4RowOk ((81,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock81KeysPart9Item1 : decide (((81,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232 (by decide))

theorem case4SourceBlock81RowsPart9Item2 : case4RowOk ((81,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((81,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock81RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock81KeysPart9Item2 : decide (((81,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((81,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233 (by decide))

theorem case4SourceBlock81RowsPart9 : case4RowsForBlock81Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock81Part9, List.all_cons, List.all_nil, case4SourceBlock81RowsPart9Item0, case4SourceBlock81RowsPart9Item1, case4SourceBlock81RowsPart9Item2, Bool.true_and]

theorem case4SourceBlock81KeysPart9 :
    case4RowsForBlock81Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock81KeysPart9Item0 (case4BoolAndTrue case4SourceBlock81KeysPart9Item1 (case4BoolAndTrue case4SourceBlock81KeysPart9Item2 rfl)))

theorem case4SourceBlock81Rows :
    case4RangeCheck case4ActualBlockRowsOK 81 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock81.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock81 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock81RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock81RowsPart0 p hp

theorem case4SourceBlock81Keys :
    case4RangeCheck case4ActualBlockKeysOK 81 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock81.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock81 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock81KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock81KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
