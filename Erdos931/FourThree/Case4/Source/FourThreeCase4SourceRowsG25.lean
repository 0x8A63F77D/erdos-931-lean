module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock85Enum :
    case4RangeCheck case4RowBlockCheck 85 1 = true :=
  case4BoundedRows_check 85 (by decide +kernel)

private theorem case4SourceBlock85RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry159.2)))) = true := by decide +kernel

theorem case4SourceBlock85RowsPart0Item0 : case4RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock85KeysPart0Item0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock85RowsPart0Item1 : case4RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock85KeysPart0Item1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock85RowsPart0Item2 : case4RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock85KeysPart0Item2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock85RowsPart0Item3 : case4RowOk ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock85KeysPart0Item3 : decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock85RowsPart0 : case4RowsForBlock85Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock85Part0, List.all_cons, List.all_nil, case4SourceBlock85RowsPart0Item0, case4SourceBlock85RowsPart0Item1, case4SourceBlock85RowsPart0Item2, case4SourceBlock85RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock85KeysPart0 :
    case4RowsForBlock85Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock85KeysPart0Item0 (case4BoolAndTrue case4SourceBlock85KeysPart0Item1 (case4BoolAndTrue case4SourceBlock85KeysPart0Item2 (case4BoolAndTrue case4SourceBlock85KeysPart0Item3 rfl))))

theorem case4SourceBlock85RowsPart1Item0 : case4RowOk ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock85KeysPart1Item0 : decide (((85,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock85RowsPart1Item1 : case4RowOk ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock85KeysPart1Item1 : decide (((85,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock85RowsPart1Item2 : case4RowOk ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock85KeysPart1Item2 : decide (((85,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock85RowsPart1Item3 : case4RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock85KeysPart1Item3 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock85RowsPart1 : case4RowsForBlock85Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock85Part1, List.all_cons, List.all_nil, case4SourceBlock85RowsPart1Item0, case4SourceBlock85RowsPart1Item1, case4SourceBlock85RowsPart1Item2, case4SourceBlock85RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock85KeysPart1 :
    case4RowsForBlock85Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock85KeysPart1Item0 (case4BoolAndTrue case4SourceBlock85KeysPart1Item1 (case4BoolAndTrue case4SourceBlock85KeysPart1Item2 (case4BoolAndTrue case4SourceBlock85KeysPart1Item3 rfl))))

private theorem case4SourceBlock85RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry161.2)) && ((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry162.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry163.2))) && (((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry169.2)) && ((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry175.2)))) = true := by decide +kernel

theorem case4SourceBlock85RowsPart2Item0 : case4RowOk ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock85KeysPart2Item0 : decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock85RowsPart2Item1 : case4RowOk ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock85KeysPart2Item1 : decide (((85,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock85RowsPart2Item2 : case4RowOk ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock85KeysPart2Item2 : decide (((85,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock85RowsPart2Item3 : case4RowOk ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock85KeysPart2Item3 : decide (((85,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock85RowsPart2 : case4RowsForBlock85Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock85Part2, List.all_cons, List.all_nil, case4SourceBlock85RowsPart2Item0, case4SourceBlock85RowsPart2Item1, case4SourceBlock85RowsPart2Item2, case4SourceBlock85RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock85KeysPart2 :
    case4RowsForBlock85Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock85KeysPart2Item0 (case4BoolAndTrue case4SourceBlock85KeysPart2Item1 (case4BoolAndTrue case4SourceBlock85KeysPart2Item2 (case4BoolAndTrue case4SourceBlock85KeysPart2Item3 rfl))))

theorem case4SourceBlock85RowsPart3Item0 : case4RowOk ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock85KeysPart3Item0 : decide (((85,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock85RowsPart3Item1 : case4RowOk ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock85KeysPart3Item1 : decide (((85,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock85RowsPart3Item2 : case4RowOk ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock85KeysPart3Item2 : decide (((85,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock85RowsPart3Item3 : case4RowOk ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock85KeysPart3Item3 : decide (((85,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock85RowsPart3 : case4RowsForBlock85Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock85Part3, List.all_cons, List.all_nil, case4SourceBlock85RowsPart3Item0, case4SourceBlock85RowsPart3Item1, case4SourceBlock85RowsPart3Item2, case4SourceBlock85RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock85KeysPart3 :
    case4RowsForBlock85Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock85KeysPart3Item0 (case4BoolAndTrue case4SourceBlock85KeysPart3Item1 (case4BoolAndTrue case4SourceBlock85KeysPart3Item2 (case4BoolAndTrue case4SourceBlock85KeysPart3Item3 rfl))))

private theorem case4SourceBlock85RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock85RowsPart4Item0 : case4RowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock85KeysPart4Item0 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock85RowsPart4Item1 : case4RowOk ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock85KeysPart4Item1 : decide (((85,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock85RowsPart4Item2 : case4RowOk ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock85KeysPart4Item2 : decide (((85,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock85RowsPart4Item3 : case4RowOk ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock85KeysPart4Item3 : decide (((85,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock85RowsPart4 : case4RowsForBlock85Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock85Part4, List.all_cons, List.all_nil, case4SourceBlock85RowsPart4Item0, case4SourceBlock85RowsPart4Item1, case4SourceBlock85RowsPart4Item2, case4SourceBlock85RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock85KeysPart4 :
    case4RowsForBlock85Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock85KeysPart4Item0 (case4BoolAndTrue case4SourceBlock85KeysPart4Item1 (case4BoolAndTrue case4SourceBlock85KeysPart4Item2 (case4BoolAndTrue case4SourceBlock85KeysPart4Item3 rfl))))

theorem case4SourceBlock85RowsPart5Item0 : case4RowOk ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock85KeysPart5Item0 : decide (((85,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock85RowsPart5Item1 : case4RowOk ((85,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock85KeysPart5Item1 : decide (((85,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock85RowsPart5Item2 : case4RowOk ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock85KeysPart5Item2 : decide (((85,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock85RowsPart5Item3 : case4RowOk ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock85KeysPart5Item3 : decide (((85,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock85RowsPart5 : case4RowsForBlock85Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock85Part5, List.all_cons, List.all_nil, case4SourceBlock85RowsPart5Item0, case4SourceBlock85RowsPart5Item1, case4SourceBlock85RowsPart5Item2, case4SourceBlock85RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock85KeysPart5 :
    case4RowsForBlock85Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock85KeysPart5Item0 (case4BoolAndTrue case4SourceBlock85KeysPart5Item1 (case4BoolAndTrue case4SourceBlock85KeysPart5Item2 (case4BoolAndTrue case4SourceBlock85KeysPart5Item3 rfl))))

private theorem case4SourceBlock85RowsPart6Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry220.2)) && ((sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 85) case4BEntry223.2))) = true := by decide +kernel

theorem case4SourceBlock85RowsPart6Item0 : case4RowOk ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart6Item0_batch).1).1)
theorem case4SourceBlock85KeysPart6Item0 : decide (((85,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock85RowsPart6Item1 : case4RowOk ((85,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart6Item0_batch).1).2)
theorem case4SourceBlock85KeysPart6Item1 : decide (((85,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock85RowsPart6Item2 : case4RowOk ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart6Item0_batch).2).1)
theorem case4SourceBlock85KeysPart6Item2 : decide (((85,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock85RowsPart6Item3 : case4RowOk ((85,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((85,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock85RowsPart6Item0_batch).2).2)
theorem case4SourceBlock85KeysPart6Item3 : decide (((85,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((85,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock85RowsPart6 : case4RowsForBlock85Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock85Part6, List.all_cons, List.all_nil, case4SourceBlock85RowsPart6Item0, case4SourceBlock85RowsPart6Item1, case4SourceBlock85RowsPart6Item2, case4SourceBlock85RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock85KeysPart6 :
    case4RowsForBlock85Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock85KeysPart6Item0 (case4BoolAndTrue case4SourceBlock85KeysPart6Item1 (case4BoolAndTrue case4SourceBlock85KeysPart6Item2 (case4BoolAndTrue case4SourceBlock85KeysPart6Item3 rfl))))

theorem case4SourceBlock85Rows :
    case4RangeCheck case4ActualBlockRowsOK 85 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock85.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock85 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock85RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock85RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock85RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock85RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock85RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock85RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock85RowsPart0 p hp

theorem case4SourceBlock85Keys :
    case4RangeCheck case4ActualBlockKeysOK 85 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock85.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock85 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock85KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock85KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock85KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock85KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock85KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock85KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock85KeysPart0 p hp


theorem case4SourceBlock86Enum :
    case4RangeCheck case4RowBlockCheck 86 1 = true :=
  case4BoundedRows_check 86 (by decide +kernel)

private theorem case4SourceBlock86RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry159.2)) && ((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry161.2)))) = true := by decide +kernel

theorem case4SourceBlock86RowsPart0Item0 : case4RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock86KeysPart0Item0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock86RowsPart0Item1 : case4RowOk ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock86KeysPart0Item1 : decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock86RowsPart0Item2 : case4RowOk ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock86KeysPart0Item2 : decide (((86,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock86RowsPart0Item3 : case4RowOk ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock86KeysPart0Item3 : decide (((86,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock86RowsPart0 : case4RowsForBlock86Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock86Part0, List.all_cons, List.all_nil, case4SourceBlock86RowsPart0Item0, case4SourceBlock86RowsPart0Item1, case4SourceBlock86RowsPart0Item2, case4SourceBlock86RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock86KeysPart0 :
    case4RowsForBlock86Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock86KeysPart0Item0 (case4BoolAndTrue case4SourceBlock86KeysPart0Item1 (case4BoolAndTrue case4SourceBlock86KeysPart0Item2 (case4BoolAndTrue case4SourceBlock86KeysPart0Item3 rfl))))

theorem case4SourceBlock86RowsPart1Item0 : case4RowOk ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock86KeysPart1Item0 : decide (((86,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock86RowsPart1Item1 : case4RowOk ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock86KeysPart1Item1 : decide (((86,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock86RowsPart1Item2 : case4RowOk ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock86KeysPart1Item2 : decide (((86,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock86RowsPart1Item3 : case4RowOk ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock86KeysPart1Item3 : decide (((86,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock86RowsPart1 : case4RowsForBlock86Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock86Part1, List.all_cons, List.all_nil, case4SourceBlock86RowsPart1Item0, case4SourceBlock86RowsPart1Item1, case4SourceBlock86RowsPart1Item2, case4SourceBlock86RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock86KeysPart1 :
    case4RowsForBlock86Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock86KeysPart1Item0 (case4BoolAndTrue case4SourceBlock86KeysPart1Item1 (case4BoolAndTrue case4SourceBlock86KeysPart1Item2 (case4BoolAndTrue case4SourceBlock86KeysPart1Item3 rfl))))

private theorem case4SourceBlock86RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry210.2)) && ((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry212.2))) && (((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry213.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry214.2)) && ((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry215.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry216.2)))) = true := by decide +kernel

theorem case4SourceBlock86RowsPart2Item0 : case4RowOk ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock86KeysPart2Item0 : decide (((86,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock86RowsPart2Item1 : case4RowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock86KeysPart2Item1 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock86RowsPart2Item2 : case4RowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock86KeysPart2Item2 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock86RowsPart2Item3 : case4RowOk ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock86KeysPart2Item3 : decide (((86,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock86RowsPart2 : case4RowsForBlock86Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock86Part2, List.all_cons, List.all_nil, case4SourceBlock86RowsPart2Item0, case4SourceBlock86RowsPart2Item1, case4SourceBlock86RowsPart2Item2, case4SourceBlock86RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock86KeysPart2 :
    case4RowsForBlock86Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock86KeysPart2Item0 (case4BoolAndTrue case4SourceBlock86KeysPart2Item1 (case4BoolAndTrue case4SourceBlock86KeysPart2Item2 (case4BoolAndTrue case4SourceBlock86KeysPart2Item3 rfl))))

theorem case4SourceBlock86RowsPart3Item0 : case4RowOk ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock86KeysPart3Item0 : decide (((86,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock86RowsPart3Item1 : case4RowOk ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock86KeysPart3Item1 : decide (((86,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock86RowsPart3Item2 : case4RowOk ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock86KeysPart3Item2 : decide (((86,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock86RowsPart3Item3 : case4RowOk ((86,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock86KeysPart3Item3 : decide (((86,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock86RowsPart3 : case4RowsForBlock86Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock86Part3, List.all_cons, List.all_nil, case4SourceBlock86RowsPart3Item0, case4SourceBlock86RowsPart3Item1, case4SourceBlock86RowsPart3Item2, case4SourceBlock86RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock86KeysPart3 :
    case4RowsForBlock86Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock86KeysPart3Item0 (case4BoolAndTrue case4SourceBlock86KeysPart3Item1 (case4BoolAndTrue case4SourceBlock86KeysPart3Item2 (case4BoolAndTrue case4SourceBlock86KeysPart3Item3 rfl))))

private theorem case4SourceBlock86RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry218.2)) && ((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry220.2))) && (((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry221.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry222.2)) && ((sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry223.2) && (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry224.2)))) = true := by decide +kernel

theorem case4SourceBlock86RowsPart4Item0 : case4RowOk ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock86KeysPart4Item0 : decide (((86,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock86RowsPart4Item1 : case4RowOk ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock86KeysPart4Item1 : decide (((86,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock86RowsPart4Item2 : case4RowOk ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock86KeysPart4Item2 : decide (((86,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock86RowsPart4Item3 : case4RowOk ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock86KeysPart4Item3 : decide (((86,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock86RowsPart4 : case4RowsForBlock86Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock86Part4, List.all_cons, List.all_nil, case4SourceBlock86RowsPart4Item0, case4SourceBlock86RowsPart4Item1, case4SourceBlock86RowsPart4Item2, case4SourceBlock86RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock86KeysPart4 :
    case4RowsForBlock86Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock86KeysPart4Item0 (case4BoolAndTrue case4SourceBlock86KeysPart4Item1 (case4BoolAndTrue case4SourceBlock86KeysPart4Item2 (case4BoolAndTrue case4SourceBlock86KeysPart4Item3 rfl))))

theorem case4SourceBlock86RowsPart5Item0 : case4RowOk ((86,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock86KeysPart5Item0 : decide (((86,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock86RowsPart5Item1 : case4RowOk ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock86KeysPart5Item1 : decide (((86,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock86RowsPart5Item2 : case4RowOk ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock86KeysPart5Item2 : decide (((86,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock86RowsPart5Item3 : case4RowOk ((86,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock86RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock86KeysPart5Item3 : decide (((86,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock86RowsPart5 : case4RowsForBlock86Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock86Part5, List.all_cons, List.all_nil, case4SourceBlock86RowsPart5Item0, case4SourceBlock86RowsPart5Item1, case4SourceBlock86RowsPart5Item2, case4SourceBlock86RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock86KeysPart5 :
    case4RowsForBlock86Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock86KeysPart5Item0 (case4BoolAndTrue case4SourceBlock86KeysPart5Item1 (case4BoolAndTrue case4SourceBlock86KeysPart5Item2 (case4BoolAndTrue case4SourceBlock86KeysPart5Item3 rfl))))

private theorem case4SourceBlock86RowsPart6Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 86) case4BEntry225.2) = true := by decide +kernel

theorem case4SourceBlock86RowsPart6Item0 : case4RowOk ((86,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((86,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero case4SourceBlock86RowsPart6Item0_batch)
theorem case4SourceBlock86KeysPart6Item0 : decide (((86,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((86,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock86RowsPart6 : case4RowsForBlock86Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock86Part6, List.all_cons, List.all_nil, case4SourceBlock86RowsPart6Item0, Bool.true_and]

theorem case4SourceBlock86KeysPart6 :
    case4RowsForBlock86Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock86KeysPart6Item0 rfl)

theorem case4SourceBlock86Rows :
    case4RangeCheck case4ActualBlockRowsOK 86 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock86.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock86 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock86RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock86RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock86RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock86RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock86RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock86RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock86RowsPart0 p hp

theorem case4SourceBlock86Keys :
    case4RangeCheck case4ActualBlockKeysOK 86 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock86.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock86 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock86KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock86KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock86KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock86KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock86KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock86KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock86KeysPart0 p hp


theorem case4SourceBlock87Enum :
    case4RangeCheck case4RowBlockCheck 87 1 = true :=
  case4BoundedRows_check 87 (by decide +kernel)

private theorem case4SourceBlock87RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry159.2))) && (((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry213.2)))) = true := by decide +kernel

theorem case4SourceBlock87RowsPart0Item0 : case4RowOk ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock87KeysPart0Item0 : decide (((87,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock87RowsPart0Item1 : case4RowOk ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock87KeysPart0Item1 : decide (((87,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock87RowsPart0Item2 : case4RowOk ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock87KeysPart0Item2 : decide (((87,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock87RowsPart0Item3 : case4RowOk ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock87KeysPart0Item3 : decide (((87,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock87RowsPart0 : case4RowsForBlock87Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock87Part0, List.all_cons, List.all_nil, case4SourceBlock87RowsPart0Item0, case4SourceBlock87RowsPart0Item1, case4SourceBlock87RowsPart0Item2, case4SourceBlock87RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock87KeysPart0 :
    case4RowsForBlock87Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock87KeysPart0Item0 (case4BoolAndTrue case4SourceBlock87KeysPart0Item1 (case4BoolAndTrue case4SourceBlock87KeysPart0Item2 (case4BoolAndTrue case4SourceBlock87KeysPart0Item3 rfl))))

theorem case4SourceBlock87RowsPart1Item0 : case4RowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock87KeysPart1Item0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock87RowsPart1Item1 : case4RowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock87KeysPart1Item1 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock87RowsPart1Item2 : case4RowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock87KeysPart1Item2 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock87RowsPart1Item3 : case4RowOk ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock87KeysPart1Item3 : decide (((87,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock87RowsPart1 : case4RowsForBlock87Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock87Part1, List.all_cons, List.all_nil, case4SourceBlock87RowsPart1Item0, case4SourceBlock87RowsPart1Item1, case4SourceBlock87RowsPart1Item2, case4SourceBlock87RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock87KeysPart1 :
    case4RowsForBlock87Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock87KeysPart1Item0 (case4BoolAndTrue case4SourceBlock87KeysPart1Item1 (case4BoolAndTrue case4SourceBlock87KeysPart1Item2 (case4BoolAndTrue case4SourceBlock87KeysPart1Item3 rfl))))

private theorem case4SourceBlock87RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry228.2))) && (((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry218.2)) && ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry220.2)))) = true := by decide +kernel

theorem case4SourceBlock87RowsPart2Item0 : case4RowOk ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock87KeysPart2Item0 : decide (((87,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock87RowsPart2Item1 : case4RowOk ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock87KeysPart2Item1 : decide (((87,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock87RowsPart2Item2 : case4RowOk ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock87KeysPart2Item2 : decide (((87,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock87RowsPart2Item3 : case4RowOk ((87,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock87KeysPart2Item3 : decide (((87,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock87RowsPart2 : case4RowsForBlock87Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock87Part2, List.all_cons, List.all_nil, case4SourceBlock87RowsPart2Item0, case4SourceBlock87RowsPart2Item1, case4SourceBlock87RowsPart2Item2, case4SourceBlock87RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock87KeysPart2 :
    case4RowsForBlock87Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock87KeysPart2Item0 (case4BoolAndTrue case4SourceBlock87KeysPart2Item1 (case4BoolAndTrue case4SourceBlock87KeysPart2Item2 (case4BoolAndTrue case4SourceBlock87KeysPart2Item3 rfl))))

theorem case4SourceBlock87RowsPart3Item0 : case4RowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock87KeysPart3Item0 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock87RowsPart3Item1 : case4RowOk ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock87KeysPart3Item1 : decide (((87,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock87RowsPart3Item2 : case4RowOk ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock87KeysPart3Item2 : decide (((87,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock87RowsPart3Item3 : case4RowOk ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock87KeysPart3Item3 : decide (((87,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock87RowsPart3 : case4RowsForBlock87Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock87Part3, List.all_cons, List.all_nil, case4SourceBlock87RowsPart3Item0, case4SourceBlock87RowsPart3Item1, case4SourceBlock87RowsPart3Item2, case4SourceBlock87RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock87KeysPart3 :
    case4RowsForBlock87Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock87KeysPart3Item0 (case4BoolAndTrue case4SourceBlock87KeysPart3Item1 (case4BoolAndTrue case4SourceBlock87KeysPart3Item2 (case4BoolAndTrue case4SourceBlock87KeysPart3Item3 rfl))))

private theorem case4SourceBlock87RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry221.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry229.2)) && ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry223.2))) && (((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry230.2)) && ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry225.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry231.2)))) = true := by decide +kernel

theorem case4SourceBlock87RowsPart4Item0 : case4RowOk ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock87KeysPart4Item0 : decide (((87,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock87RowsPart4Item1 : case4RowOk ((87,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock87KeysPart4Item1 : decide (((87,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock87RowsPart4Item2 : case4RowOk ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock87KeysPart4Item2 : decide (((87,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock87RowsPart4Item3 : case4RowOk ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock87KeysPart4Item3 : decide (((87,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock87RowsPart4 : case4RowsForBlock87Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock87Part4, List.all_cons, List.all_nil, case4SourceBlock87RowsPart4Item0, case4SourceBlock87RowsPart4Item1, case4SourceBlock87RowsPart4Item2, case4SourceBlock87RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock87KeysPart4 :
    case4RowsForBlock87Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock87KeysPart4Item0 (case4BoolAndTrue case4SourceBlock87KeysPart4Item1 (case4BoolAndTrue case4SourceBlock87KeysPart4Item2 (case4BoolAndTrue case4SourceBlock87KeysPart4Item3 rfl))))

theorem case4SourceBlock87RowsPart5Item0 : case4RowOk ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock87KeysPart5Item0 : decide (((87,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock87RowsPart5Item1 : case4RowOk ((87,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock87KeysPart5Item1 : decide (((87,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock87RowsPart5Item2 : case4RowOk ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock87KeysPart5Item2 : decide (((87,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock87RowsPart5Item3 : case4RowOk ((87,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock87KeysPart5Item3 : decide (((87,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock87RowsPart5 : case4RowsForBlock87Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock87Part5, List.all_cons, List.all_nil, case4SourceBlock87RowsPart5Item0, case4SourceBlock87RowsPart5Item1, case4SourceBlock87RowsPart5Item2, case4SourceBlock87RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock87KeysPart5 :
    case4RowsForBlock87Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock87KeysPart5Item0 (case4BoolAndTrue case4SourceBlock87KeysPart5Item1 (case4BoolAndTrue case4SourceBlock87KeysPart5Item2 (case4BoolAndTrue case4SourceBlock87KeysPart5Item3 rfl))))

private theorem case4SourceBlock87RowsPart6Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry239.2) && ((sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry240.2) && (sparseRow (case4LookupBlock case4BlockCache 87) case4BEntry226.2))) = true := by decide +kernel

theorem case4SourceBlock87RowsPart6Item0 : case4RowOk ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock87RowsPart6Item0_batch).1)
theorem case4SourceBlock87KeysPart6Item0 : decide (((87,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock87RowsPart6Item1 : case4RowOk ((87,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart6Item0_batch).2).1)
theorem case4SourceBlock87KeysPart6Item1 : decide (((87,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock87RowsPart6Item2 : case4RowOk ((87,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((87,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock87RowsPart6Item0_batch).2).2)
theorem case4SourceBlock87KeysPart6Item2 : decide (((87,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((87,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock87RowsPart6 : case4RowsForBlock87Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock87Part6, List.all_cons, List.all_nil, case4SourceBlock87RowsPart6Item0, case4SourceBlock87RowsPart6Item1, case4SourceBlock87RowsPart6Item2, Bool.true_and]

theorem case4SourceBlock87KeysPart6 :
    case4RowsForBlock87Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((87,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock87KeysPart6Item0 (case4BoolAndTrue case4SourceBlock87KeysPart6Item1 (case4BoolAndTrue case4SourceBlock87KeysPart6Item2 rfl)))

theorem case4SourceBlock87Rows :
    case4RangeCheck case4ActualBlockRowsOK 87 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock87.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock87 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock87RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock87RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock87RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock87RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock87RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock87RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock87RowsPart0 p hp

theorem case4SourceBlock87Keys :
    case4RangeCheck case4ActualBlockKeysOK 87 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock87.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock87 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock87KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock87KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock87KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock87KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock87KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock87KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock87KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
