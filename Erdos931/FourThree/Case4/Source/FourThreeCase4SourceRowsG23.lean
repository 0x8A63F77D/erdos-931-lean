module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock82Enum :
    case4RangeCheck case4RowBlockCheck 82 1 = true :=
  case4BoundedRows_check 82 (by decide +kernel)

private theorem case4SourceBlock82RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry211.2))) && (((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry215.2)))) = true := by decide +kernel

theorem case4SourceBlock82RowsPart0Item0 : case4RowOk ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock82KeysPart0Item0 : decide (((82,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock82RowsPart0Item1 : case4RowOk ((82,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock82KeysPart0Item1 : decide (((82,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock82RowsPart0Item2 : case4RowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock82KeysPart0Item2 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock82RowsPart0Item3 : case4RowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock82KeysPart0Item3 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock82RowsPart0 : case4RowsForBlock82Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part0, List.all_cons, List.all_nil, case4SourceBlock82RowsPart0Item0, case4SourceBlock82RowsPart0Item1, case4SourceBlock82RowsPart0Item2, case4SourceBlock82RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart0 :
    case4RowsForBlock82Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart0Item0 (case4BoolAndTrue case4SourceBlock82KeysPart0Item1 (case4BoolAndTrue case4SourceBlock82KeysPart0Item2 (case4BoolAndTrue case4SourceBlock82KeysPart0Item3 rfl))))

theorem case4SourceBlock82RowsPart1Item0 : case4RowOk ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock82KeysPart1Item0 : decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock82RowsPart1Item1 : case4RowOk ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock82KeysPart1Item1 : decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock82RowsPart1Item2 : case4RowOk ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock82KeysPart1Item2 : decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock82RowsPart1Item3 : case4RowOk ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock82KeysPart1Item3 : decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock82RowsPart1 : case4RowsForBlock82Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part1, List.all_cons, List.all_nil, case4SourceBlock82RowsPart1Item0, case4SourceBlock82RowsPart1Item1, case4SourceBlock82RowsPart1Item2, case4SourceBlock82RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart1 :
    case4RowsForBlock82Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart1Item0 (case4BoolAndTrue case4SourceBlock82KeysPart1Item1 (case4BoolAndTrue case4SourceBlock82KeysPart1Item2 (case4BoolAndTrue case4SourceBlock82KeysPart1Item3 rfl))))

private theorem case4SourceBlock82RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry228.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry234.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry243.2))) && (((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry218.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry220.2)))) = true := by decide +kernel

theorem case4SourceBlock82RowsPart2Item0 : case4RowOk ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock82KeysPart2Item0 : decide (((82,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock82RowsPart2Item1 : case4RowOk ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock82KeysPart2Item1 : decide (((82,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock82RowsPart2Item2 : case4RowOk ((82,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock82KeysPart2Item2 : decide (((82,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234 (by decide))

theorem case4SourceBlock82RowsPart2Item3 : case4RowOk ((82,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry243 case4BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock82KeysPart2Item3 : decide (((82,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry243 case4BEntryMem243 (by decide))

theorem case4SourceBlock82RowsPart2 : case4RowsForBlock82Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part2, List.all_cons, List.all_nil, case4SourceBlock82RowsPart2Item0, case4SourceBlock82RowsPart2Item1, case4SourceBlock82RowsPart2Item2, case4SourceBlock82RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart2 :
    case4RowsForBlock82Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart2Item0 (case4BoolAndTrue case4SourceBlock82KeysPart2Item1 (case4BoolAndTrue case4SourceBlock82KeysPart2Item2 (case4BoolAndTrue case4SourceBlock82KeysPart2Item3 rfl))))

theorem case4SourceBlock82RowsPart3Item0 : case4RowOk ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock82KeysPart3Item0 : decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock82RowsPart3Item1 : case4RowOk ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock82KeysPart3Item1 : decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock82RowsPart3Item2 : case4RowOk ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock82KeysPart3Item2 : decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock82RowsPart3Item3 : case4RowOk ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock82KeysPart3Item3 : decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock82RowsPart3 : case4RowsForBlock82Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part3, List.all_cons, List.all_nil, case4SourceBlock82RowsPart3Item0, case4SourceBlock82RowsPart3Item1, case4SourceBlock82RowsPart3Item2, case4SourceBlock82RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart3 :
    case4RowsForBlock82Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart3Item0 (case4BoolAndTrue case4SourceBlock82KeysPart3Item1 (case4BoolAndTrue case4SourceBlock82KeysPart3Item2 (case4BoolAndTrue case4SourceBlock82KeysPart3Item3 rfl))))

private theorem case4SourceBlock82RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry221.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry229.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry235.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry244.2))) && (((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry223.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry230.2)))) = true := by decide +kernel

theorem case4SourceBlock82RowsPart4Item0 : case4RowOk ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock82KeysPart4Item0 : decide (((82,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock82RowsPart4Item1 : case4RowOk ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock82KeysPart4Item1 : decide (((82,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock82RowsPart4Item2 : case4RowOk ((82,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock82KeysPart4Item2 : decide (((82,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235 (by decide))

theorem case4SourceBlock82RowsPart4Item3 : case4RowOk ((82,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry244 case4BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock82KeysPart4Item3 : decide (((82,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry244 case4BEntryMem244 (by decide))

theorem case4SourceBlock82RowsPart4 : case4RowsForBlock82Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part4, List.all_cons, List.all_nil, case4SourceBlock82RowsPart4Item0, case4SourceBlock82RowsPart4Item1, case4SourceBlock82RowsPart4Item2, case4SourceBlock82RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart4 :
    case4RowsForBlock82Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart4Item0 (case4BoolAndTrue case4SourceBlock82KeysPart4Item1 (case4BoolAndTrue case4SourceBlock82KeysPart4Item2 (case4BoolAndTrue case4SourceBlock82KeysPart4Item3 rfl))))

theorem case4SourceBlock82RowsPart5Item0 : case4RowOk ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock82KeysPart5Item0 : decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock82RowsPart5Item1 : case4RowOk ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock82KeysPart5Item1 : decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock82RowsPart5Item2 : case4RowOk ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock82KeysPart5Item2 : decide (((82,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock82RowsPart5Item3 : case4RowOk ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock82KeysPart5Item3 : decide (((82,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock82RowsPart5 : case4RowsForBlock82Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part5, List.all_cons, List.all_nil, case4SourceBlock82RowsPart5Item0, case4SourceBlock82RowsPart5Item1, case4SourceBlock82RowsPart5Item2, case4SourceBlock82RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart5 :
    case4RowsForBlock82Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart5Item0 (case4BoolAndTrue case4SourceBlock82KeysPart5Item1 (case4BoolAndTrue case4SourceBlock82KeysPart5Item2 (case4BoolAndTrue case4SourceBlock82KeysPart5Item3 rfl))))

private theorem case4SourceBlock82RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry236.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry245.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry225.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry231.2))) && (((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry237.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry246.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry238.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry247.2)))) = true := by decide +kernel

theorem case4SourceBlock82RowsPart6Item0 : case4RowOk ((82,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock82KeysPart6Item0 : decide (((82,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236 (by decide))

theorem case4SourceBlock82RowsPart6Item1 : case4RowOk ((82,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry245 case4BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock82KeysPart6Item1 : decide (((82,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry245 case4BEntryMem245 (by decide))

theorem case4SourceBlock82RowsPart6Item2 : case4RowOk ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock82KeysPart6Item2 : decide (((82,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock82RowsPart6Item3 : case4RowOk ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock82KeysPart6Item3 : decide (((82,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock82RowsPart6 : case4RowsForBlock82Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part6, List.all_cons, List.all_nil, case4SourceBlock82RowsPart6Item0, case4SourceBlock82RowsPart6Item1, case4SourceBlock82RowsPart6Item2, case4SourceBlock82RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart6 :
    case4RowsForBlock82Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart6Item0 (case4BoolAndTrue case4SourceBlock82KeysPart6Item1 (case4BoolAndTrue case4SourceBlock82KeysPart6Item2 (case4BoolAndTrue case4SourceBlock82KeysPart6Item3 rfl))))

theorem case4SourceBlock82RowsPart7Item0 : case4RowOk ((82,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock82KeysPart7Item0 : decide (((82,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237 (by decide))

theorem case4SourceBlock82RowsPart7Item1 : case4RowOk ((82,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry246 case4BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock82KeysPart7Item1 : decide (((82,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry246 case4BEntryMem246 (by decide))

theorem case4SourceBlock82RowsPart7Item2 : case4RowOk ((82,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock82KeysPart7Item2 : decide (((82,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238 (by decide))

theorem case4SourceBlock82RowsPart7Item3 : case4RowOk ((82,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry247 case4BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock82KeysPart7Item3 : decide (((82,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry247 case4BEntryMem247 (by decide))

theorem case4SourceBlock82RowsPart7 : case4RowsForBlock82Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part7, List.all_cons, List.all_nil, case4SourceBlock82RowsPart7Item0, case4SourceBlock82RowsPart7Item1, case4SourceBlock82RowsPart7Item2, case4SourceBlock82RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart7 :
    case4RowsForBlock82Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart7Item0 (case4BoolAndTrue case4SourceBlock82KeysPart7Item1 (case4BoolAndTrue case4SourceBlock82KeysPart7Item2 (case4BoolAndTrue case4SourceBlock82KeysPart7Item3 rfl))))

private theorem case4SourceBlock82RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry239.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry240.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry248.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry249.2))) && (((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry261.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry250.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry251.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry263.2)))) = true := by decide +kernel

theorem case4SourceBlock82RowsPart8Item0 : case4RowOk ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock82KeysPart8Item0 : decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock82RowsPart8Item1 : case4RowOk ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock82KeysPart8Item1 : decide (((82,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock82RowsPart8Item2 : case4RowOk ((82,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock82KeysPart8Item2 : decide (((82,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock82RowsPart8Item3 : case4RowOk ((82,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock82KeysPart8Item3 : decide (((82,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249 (by decide))

theorem case4SourceBlock82RowsPart8 : case4RowsForBlock82Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part8, List.all_cons, List.all_nil, case4SourceBlock82RowsPart8Item0, case4SourceBlock82RowsPart8Item1, case4SourceBlock82RowsPart8Item2, case4SourceBlock82RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart8 :
    case4RowsForBlock82Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart8Item0 (case4BoolAndTrue case4SourceBlock82KeysPart8Item1 (case4BoolAndTrue case4SourceBlock82KeysPart8Item2 (case4BoolAndTrue case4SourceBlock82KeysPart8Item3 rfl))))

theorem case4SourceBlock82RowsPart9Item0 : case4RowOk ((82,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock82KeysPart9Item0 : decide (((82,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261 (by decide))

theorem case4SourceBlock82RowsPart9Item1 : case4RowOk ((82,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock82KeysPart9Item1 : decide (((82,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock82RowsPart9Item2 : case4RowOk ((82,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock82KeysPart9Item2 : decide (((82,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251 (by decide))

theorem case4SourceBlock82RowsPart9Item3 : case4RowOk ((82,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock82KeysPart9Item3 : decide (((82,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263 (by decide))

theorem case4SourceBlock82RowsPart9 : case4RowsForBlock82Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part9, List.all_cons, List.all_nil, case4SourceBlock82RowsPart9Item0, case4SourceBlock82RowsPart9Item1, case4SourceBlock82RowsPart9Item2, case4SourceBlock82RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart9 :
    case4RowsForBlock82Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart9Item0 (case4BoolAndTrue case4SourceBlock82KeysPart9Item1 (case4BoolAndTrue case4SourceBlock82KeysPart9Item2 (case4BoolAndTrue case4SourceBlock82KeysPart9Item3 rfl))))

private theorem case4SourceBlock82RowsPart10Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry265.2) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry226.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry227.2))) && (((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry232.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry241.2)) && ((sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry233.2) && (sparseRow (case4LookupBlock case4BlockCache 82) case4BEntry242.2)))) = true := by decide +kernel

theorem case4SourceBlock82RowsPart10Item0 : case4RowOk ((82,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart10Item0_batch).1).1)
theorem case4SourceBlock82KeysPart10Item0 : decide (((82,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265 (by decide))

theorem case4SourceBlock82RowsPart10Item1 : case4RowOk ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock82KeysPart10Item1 : decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock82RowsPart10Item2 : case4RowOk ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock82KeysPart10Item2 : decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock82RowsPart10Item3 : case4RowOk ((82,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock82KeysPart10Item3 : decide (((82,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232 (by decide))

theorem case4SourceBlock82RowsPart10 : case4RowsForBlock82Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part10, List.all_cons, List.all_nil, case4SourceBlock82RowsPart10Item0, case4SourceBlock82RowsPart10Item1, case4SourceBlock82RowsPart10Item2, case4SourceBlock82RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock82KeysPart10 :
    case4RowsForBlock82Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart10Item0 (case4BoolAndTrue case4SourceBlock82KeysPart10Item1 (case4BoolAndTrue case4SourceBlock82KeysPart10Item2 (case4BoolAndTrue case4SourceBlock82KeysPart10Item3 rfl))))

theorem case4SourceBlock82RowsPart11Item0 : case4RowOk ((82,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock82KeysPart11Item0 : decide (((82,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241 (by decide))

theorem case4SourceBlock82RowsPart11Item1 : case4RowOk ((82,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock82KeysPart11Item1 : decide (((82,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233 (by decide))

theorem case4SourceBlock82RowsPart11Item2 : case4RowOk ((82,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((82,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock82RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock82KeysPart11Item2 : decide (((82,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((82,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242 (by decide))

theorem case4SourceBlock82RowsPart11 : case4RowsForBlock82Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock82Part11, List.all_cons, List.all_nil, case4SourceBlock82RowsPart11Item0, case4SourceBlock82RowsPart11Item1, case4SourceBlock82RowsPart11Item2, Bool.true_and]

theorem case4SourceBlock82KeysPart11 :
    case4RowsForBlock82Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock82KeysPart11Item0 (case4BoolAndTrue case4SourceBlock82KeysPart11Item1 (case4BoolAndTrue case4SourceBlock82KeysPart11Item2 rfl)))

theorem case4SourceBlock82Rows :
    case4RangeCheck case4ActualBlockRowsOK 82 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock82.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock82 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock82RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock82RowsPart0 p hp

theorem case4SourceBlock82Keys :
    case4RangeCheck case4ActualBlockKeysOK 82 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock82.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock82 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock82KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock82KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
