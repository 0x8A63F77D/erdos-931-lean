module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock83Enum :
    case4RangeCheck case4RowBlockCheck 83 1 = true :=
  case4BoundedRows_check 83 (by decide +kernel)

private theorem case4SourceBlock83RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry228.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart0Item0 : case4RowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart0Item0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock83RowsPart0Item1 : case4RowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart0Item1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock83RowsPart0Item2 : case4RowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart0Item2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock83RowsPart0Item3 : case4RowOk ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart0Item3 : decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock83RowsPart0 : case4RowsForBlock83Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part0, List.all_cons, List.all_nil, case4SourceBlock83RowsPart0Item0, case4SourceBlock83RowsPart0Item1, case4SourceBlock83RowsPart0Item2, case4SourceBlock83RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart0 :
    case4RowsForBlock83Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart0Item0 (case4BoolAndTrue case4SourceBlock83KeysPart0Item1 (case4BoolAndTrue case4SourceBlock83KeysPart0Item2 (case4BoolAndTrue case4SourceBlock83KeysPart0Item3 rfl))))

theorem case4SourceBlock83RowsPart1Item0 : case4RowOk ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart1Item0 : decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock83RowsPart1Item1 : case4RowOk ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart1Item1 : decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock83RowsPart1Item2 : case4RowOk ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart1Item2 : decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock83RowsPart1Item3 : case4RowOk ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart1Item3 : decide (((83,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock83RowsPart1 : case4RowsForBlock83Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part1, List.all_cons, List.all_nil, case4SourceBlock83RowsPart1Item0, case4SourceBlock83RowsPart1Item1, case4SourceBlock83RowsPart1Item2, case4SourceBlock83RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart1 :
    case4RowsForBlock83Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart1Item0 (case4BoolAndTrue case4SourceBlock83KeysPart1Item1 (case4BoolAndTrue case4SourceBlock83KeysPart1Item2 (case4BoolAndTrue case4SourceBlock83KeysPart1Item3 rfl))))

private theorem case4SourceBlock83RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry234.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry243.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry255.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry217.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry219.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry221.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart2Item0 : case4RowOk ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart2Item0 : decide (((83,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234 (by decide))

theorem case4SourceBlock83RowsPart2Item1 : case4RowOk ((83,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry243 case4BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart2Item1 : decide (((83,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry243 case4BEntryMem243 (by decide))

theorem case4SourceBlock83RowsPart2Item2 : case4RowOk ((83,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry255 case4BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart2Item2 : decide (((83,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry255 case4BEntryMem255 (by decide))

theorem case4SourceBlock83RowsPart2Item3 : case4RowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart2Item3 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock83RowsPart2 : case4RowsForBlock83Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part2, List.all_cons, List.all_nil, case4SourceBlock83RowsPart2Item0, case4SourceBlock83RowsPart2Item1, case4SourceBlock83RowsPart2Item2, case4SourceBlock83RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart2 :
    case4RowsForBlock83Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart2Item0 (case4BoolAndTrue case4SourceBlock83KeysPart2Item1 (case4BoolAndTrue case4SourceBlock83KeysPart2Item2 (case4BoolAndTrue case4SourceBlock83KeysPart2Item3 rfl))))

theorem case4SourceBlock83RowsPart3Item0 : case4RowOk ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart3Item0 : decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock83RowsPart3Item1 : case4RowOk ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart3Item1 : decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock83RowsPart3Item2 : case4RowOk ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart3Item2 : decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock83RowsPart3Item3 : case4RowOk ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart3Item3 : decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock83RowsPart3 : case4RowsForBlock83Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part3, List.all_cons, List.all_nil, case4SourceBlock83RowsPart3Item0, case4SourceBlock83RowsPart3Item1, case4SourceBlock83RowsPart3Item2, case4SourceBlock83RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart3 :
    case4RowsForBlock83Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart3Item0 (case4BoolAndTrue case4SourceBlock83KeysPart3Item1 (case4BoolAndTrue case4SourceBlock83KeysPart3Item2 (case4BoolAndTrue case4SourceBlock83KeysPart3Item3 rfl))))

private theorem case4SourceBlock83RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry229.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry235.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry244.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry256.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry223.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry230.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart4Item0 : case4RowOk ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart4Item0 : decide (((83,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock83RowsPart4Item1 : case4RowOk ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart4Item1 : decide (((83,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235 (by decide))

theorem case4SourceBlock83RowsPart4Item2 : case4RowOk ((83,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry244 case4BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart4Item2 : decide (((83,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry244 case4BEntryMem244 (by decide))

theorem case4SourceBlock83RowsPart4Item3 : case4RowOk ((83,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry256 case4BEntryMem256
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart4Item3 : decide (((83,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry256 case4BEntryMem256 (by decide))

theorem case4SourceBlock83RowsPart4 : case4RowsForBlock83Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part4, List.all_cons, List.all_nil, case4SourceBlock83RowsPart4Item0, case4SourceBlock83RowsPart4Item1, case4SourceBlock83RowsPart4Item2, case4SourceBlock83RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart4 :
    case4RowsForBlock83Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart4Item0 (case4BoolAndTrue case4SourceBlock83KeysPart4Item1 (case4BoolAndTrue case4SourceBlock83KeysPart4Item2 (case4BoolAndTrue case4SourceBlock83KeysPart4Item3 rfl))))

theorem case4SourceBlock83RowsPart5Item0 : case4RowOk ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart5Item0 : decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock83RowsPart5Item1 : case4RowOk ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart5Item1 : decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock83RowsPart5Item2 : case4RowOk ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart5Item2 : decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock83RowsPart5Item3 : case4RowOk ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart5Item3 : decide (((83,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock83RowsPart5 : case4RowsForBlock83Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part5, List.all_cons, List.all_nil, case4SourceBlock83RowsPart5Item0, case4SourceBlock83RowsPart5Item1, case4SourceBlock83RowsPart5Item2, case4SourceBlock83RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart5 :
    case4RowsForBlock83Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart5Item0 (case4BoolAndTrue case4SourceBlock83KeysPart5Item1 (case4BoolAndTrue case4SourceBlock83KeysPart5Item2 (case4BoolAndTrue case4SourceBlock83KeysPart5Item3 rfl))))

private theorem case4SourceBlock83RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry236.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry245.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry257.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry225.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry231.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry237.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry246.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry258.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart6Item0 : case4RowOk ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart6Item0 : decide (((83,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236 (by decide))

theorem case4SourceBlock83RowsPart6Item1 : case4RowOk ((83,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry245 case4BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart6Item1 : decide (((83,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry245 case4BEntryMem245 (by decide))

theorem case4SourceBlock83RowsPart6Item2 : case4RowOk ((83,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry257 case4BEntryMem257
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart6Item2 : decide (((83,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry257 case4BEntryMem257 (by decide))

theorem case4SourceBlock83RowsPart6Item3 : case4RowOk ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart6Item3 : decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock83RowsPart6 : case4RowsForBlock83Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part6, List.all_cons, List.all_nil, case4SourceBlock83RowsPart6Item0, case4SourceBlock83RowsPart6Item1, case4SourceBlock83RowsPart6Item2, case4SourceBlock83RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart6 :
    case4RowsForBlock83Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart6Item0 (case4BoolAndTrue case4SourceBlock83KeysPart6Item1 (case4BoolAndTrue case4SourceBlock83KeysPart6Item2 (case4BoolAndTrue case4SourceBlock83KeysPart6Item3 rfl))))

theorem case4SourceBlock83RowsPart7Item0 : case4RowOk ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart7Item0 : decide (((83,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock83RowsPart7Item1 : case4RowOk ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart7Item1 : decide (((83,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237 (by decide))

theorem case4SourceBlock83RowsPart7Item2 : case4RowOk ((83,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry246 case4BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart7Item2 : decide (((83,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry246 case4BEntryMem246 (by decide))

theorem case4SourceBlock83RowsPart7Item3 : case4RowOk ((83,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry258 case4BEntryMem258
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart7Item3 : decide (((83,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry258 case4BEntryMem258 (by decide))

theorem case4SourceBlock83RowsPart7 : case4RowsForBlock83Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part7, List.all_cons, List.all_nil, case4SourceBlock83RowsPart7Item0, case4SourceBlock83RowsPart7Item1, case4SourceBlock83RowsPart7Item2, case4SourceBlock83RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart7 :
    case4RowsForBlock83Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart7Item0 (case4BoolAndTrue case4SourceBlock83KeysPart7Item1 (case4BoolAndTrue case4SourceBlock83KeysPart7Item2 (case4BoolAndTrue case4SourceBlock83KeysPart7Item3 rfl))))

private theorem case4SourceBlock83RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry238.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry247.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry259.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry260.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry239.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry240.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry248.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry249.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart8Item0 : case4RowOk ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart8Item0 : decide (((83,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238 (by decide))

theorem case4SourceBlock83RowsPart8Item1 : case4RowOk ((83,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry247 case4BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart8Item1 : decide (((83,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry247 case4BEntryMem247 (by decide))

theorem case4SourceBlock83RowsPart8Item2 : case4RowOk ((83,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry259 case4BEntryMem259
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart8Item2 : decide (((83,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry259 case4BEntryMem259 (by decide))

theorem case4SourceBlock83RowsPart8Item3 : case4RowOk ((83,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry260 case4BEntryMem260
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart8Item3 : decide (((83,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry260 case4BEntryMem260 (by decide))

theorem case4SourceBlock83RowsPart8 : case4RowsForBlock83Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part8, List.all_cons, List.all_nil, case4SourceBlock83RowsPart8Item0, case4SourceBlock83RowsPart8Item1, case4SourceBlock83RowsPart8Item2, case4SourceBlock83RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart8 :
    case4RowsForBlock83Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart8Item0 (case4BoolAndTrue case4SourceBlock83KeysPart8Item1 (case4BoolAndTrue case4SourceBlock83KeysPart8Item2 (case4BoolAndTrue case4SourceBlock83KeysPart8Item3 rfl))))

theorem case4SourceBlock83RowsPart9Item0 : case4RowOk ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart9Item0 : decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock83RowsPart9Item1 : case4RowOk ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart9Item1 : decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock83RowsPart9Item2 : case4RowOk ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart9Item2 : decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock83RowsPart9Item3 : case4RowOk ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart9Item3 : decide (((83,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249 (by decide))

theorem case4SourceBlock83RowsPart9 : case4RowsForBlock83Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part9, List.all_cons, List.all_nil, case4SourceBlock83RowsPart9Item0, case4SourceBlock83RowsPart9Item1, case4SourceBlock83RowsPart9Item2, case4SourceBlock83RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart9 :
    case4RowsForBlock83Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart9Item0 (case4BoolAndTrue case4SourceBlock83KeysPart9Item1 (case4BoolAndTrue case4SourceBlock83KeysPart9Item2 (case4BoolAndTrue case4SourceBlock83KeysPart9Item3 rfl))))

private theorem case4SourceBlock83RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry261.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry262.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry278.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry250.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry251.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry263.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry264.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry280.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart10Item0 : case4RowOk ((83,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart10Item0 : decide (((83,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261 (by decide))

theorem case4SourceBlock83RowsPart10Item1 : case4RowOk ((83,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry262 case4BEntryMem262
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart10Item1 : decide (((83,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry262 case4BEntryMem262 (by decide))

theorem case4SourceBlock83RowsPart10Item2 : case4RowOk ((83,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry278 case4BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart10Item2 : decide (((83,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry278 case4BEntryMem278 (by decide))

theorem case4SourceBlock83RowsPart10Item3 : case4RowOk ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart10Item3 : decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock83RowsPart10 : case4RowsForBlock83Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part10, List.all_cons, List.all_nil, case4SourceBlock83RowsPart10Item0, case4SourceBlock83RowsPart10Item1, case4SourceBlock83RowsPart10Item2, case4SourceBlock83RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart10 :
    case4RowsForBlock83Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart10Item0 (case4BoolAndTrue case4SourceBlock83KeysPart10Item1 (case4BoolAndTrue case4SourceBlock83KeysPart10Item2 (case4BoolAndTrue case4SourceBlock83KeysPart10Item3 rfl))))

theorem case4SourceBlock83RowsPart11Item0 : case4RowOk ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart11Item0 : decide (((83,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251 (by decide))

theorem case4SourceBlock83RowsPart11Item1 : case4RowOk ((83,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart11Item1 : decide (((83,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263 (by decide))

theorem case4SourceBlock83RowsPart11Item2 : case4RowOk ((83,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry264 case4BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart11Item2 : decide (((83,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry264 case4BEntryMem264 (by decide))

theorem case4SourceBlock83RowsPart11Item3 : case4RowOk ((83,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry280 case4BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart11Item3 : decide (((83,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry280 case4BEntryMem280 (by decide))

theorem case4SourceBlock83RowsPart11 : case4RowsForBlock83Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part11, List.all_cons, List.all_nil, case4SourceBlock83RowsPart11Item0, case4SourceBlock83RowsPart11Item1, case4SourceBlock83RowsPart11Item2, case4SourceBlock83RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart11 :
    case4RowsForBlock83Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart11Item0 (case4BoolAndTrue case4SourceBlock83KeysPart11Item1 (case4BoolAndTrue case4SourceBlock83KeysPart11Item2 (case4BoolAndTrue case4SourceBlock83KeysPart11Item3 rfl))))

private theorem case4SourceBlock83RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry265.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry266.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry282.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry284.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry267.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry286.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry287.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry289.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart12Item0 : case4RowOk ((83,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart12Item0 : decide (((83,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265 (by decide))

theorem case4SourceBlock83RowsPart12Item1 : case4RowOk ((83,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry266 case4BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart12Item1 : decide (((83,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry266 case4BEntryMem266 (by decide))

theorem case4SourceBlock83RowsPart12Item2 : case4RowOk ((83,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry282 case4BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart12Item2 : decide (((83,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry282 case4BEntryMem282 (by decide))

theorem case4SourceBlock83RowsPart12Item3 : case4RowOk ((83,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry284 case4BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart12Item3 : decide (((83,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry284 case4BEntryMem284 (by decide))

theorem case4SourceBlock83RowsPart12 : case4RowsForBlock83Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part12, List.all_cons, List.all_nil, case4SourceBlock83RowsPart12Item0, case4SourceBlock83RowsPart12Item1, case4SourceBlock83RowsPart12Item2, case4SourceBlock83RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart12 :
    case4RowsForBlock83Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart12Item0 (case4BoolAndTrue case4SourceBlock83KeysPart12Item1 (case4BoolAndTrue case4SourceBlock83KeysPart12Item2 (case4BoolAndTrue case4SourceBlock83KeysPart12Item3 rfl))))

theorem case4SourceBlock83RowsPart13Item0 : case4RowOk ((83,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry267 case4BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart13Item0 : decide (((83,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry267 case4BEntryMem267 (by decide))

theorem case4SourceBlock83RowsPart13Item1 : case4RowOk ((83,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry286 case4BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart13Item1 : decide (((83,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry286 case4BEntryMem286 (by decide))

theorem case4SourceBlock83RowsPart13Item2 : case4RowOk ((83,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry287 case4BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart13Item2 : decide (((83,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry287 case4BEntryMem287 (by decide))

theorem case4SourceBlock83RowsPart13Item3 : case4RowOk ((83,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry289 case4BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart13Item3 : decide (((83,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry289 case4BEntryMem289 (by decide))

theorem case4SourceBlock83RowsPart13 : case4RowsForBlock83Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part13, List.all_cons, List.all_nil, case4SourceBlock83RowsPart13Item0, case4SourceBlock83RowsPart13Item1, case4SourceBlock83RowsPart13Item2, case4SourceBlock83RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart13 :
    case4RowsForBlock83Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart13Item0 (case4BoolAndTrue case4SourceBlock83KeysPart13Item1 (case4BoolAndTrue case4SourceBlock83KeysPart13Item2 (case4BoolAndTrue case4SourceBlock83KeysPart13Item3 rfl))))

private theorem case4SourceBlock83RowsPart14Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry226.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry227.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry232.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry241.2))) && (((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry252.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry233.2)) && ((sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry242.2) && (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry253.2)))) = true := by decide +kernel

theorem case4SourceBlock83RowsPart14Item0 : case4RowOk ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).1).1).1)
theorem case4SourceBlock83KeysPart14Item0 : decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock83RowsPart14Item1 : case4RowOk ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).1).1).2)
theorem case4SourceBlock83KeysPart14Item1 : decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock83RowsPart14Item2 : case4RowOk ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).1).2).1)
theorem case4SourceBlock83KeysPart14Item2 : decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232 (by decide))

theorem case4SourceBlock83RowsPart14Item3 : case4RowOk ((83,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).1).2).2)
theorem case4SourceBlock83KeysPart14Item3 : decide (((83,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241 (by decide))

theorem case4SourceBlock83RowsPart14 : case4RowsForBlock83Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part14, List.all_cons, List.all_nil, case4SourceBlock83RowsPart14Item0, case4SourceBlock83RowsPart14Item1, case4SourceBlock83RowsPart14Item2, case4SourceBlock83RowsPart14Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart14 :
    case4RowsForBlock83Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart14Item0 (case4BoolAndTrue case4SourceBlock83KeysPart14Item1 (case4BoolAndTrue case4SourceBlock83KeysPart14Item2 (case4BoolAndTrue case4SourceBlock83KeysPart14Item3 rfl))))

theorem case4SourceBlock83RowsPart15Item0 : case4RowOk ((83,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry252 case4BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).2).1).1)
theorem case4SourceBlock83KeysPart15Item0 : decide (((83,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry252 case4BEntryMem252 (by decide))

theorem case4SourceBlock83RowsPart15Item1 : case4RowOk ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).2).1).2)
theorem case4SourceBlock83KeysPart15Item1 : decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233 (by decide))

theorem case4SourceBlock83RowsPart15Item2 : case4RowOk ((83,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).2).2).1)
theorem case4SourceBlock83KeysPart15Item2 : decide (((83,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242 (by decide))

theorem case4SourceBlock83RowsPart15Item3 : case4RowOk ((83,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry253 case4BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock83RowsPart14Item0_batch).2).2).2)
theorem case4SourceBlock83KeysPart15Item3 : decide (((83,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry253 case4BEntryMem253 (by decide))

theorem case4SourceBlock83RowsPart15 : case4RowsForBlock83Part15.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part15, List.all_cons, List.all_nil, case4SourceBlock83RowsPart15Item0, case4SourceBlock83RowsPart15Item1, case4SourceBlock83RowsPart15Item2, case4SourceBlock83RowsPart15Item3, Bool.true_and]

theorem case4SourceBlock83KeysPart15 :
    case4RowsForBlock83Part15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart15Item0 (case4BoolAndTrue case4SourceBlock83KeysPart15Item1 (case4BoolAndTrue case4SourceBlock83KeysPart15Item2 (case4BoolAndTrue case4SourceBlock83KeysPart15Item3 rfl))))

private theorem case4SourceBlock83RowsPart16Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 83) case4BEntry254.2) = true := by decide +kernel

theorem case4SourceBlock83RowsPart16Item0 : case4RowOk ((83,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((83,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry254 case4BEntryMem254
    (by decide) (sparseRow_zero case4SourceBlock83RowsPart16Item0_batch)
theorem case4SourceBlock83KeysPart16Item0 : decide (((83,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((83,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry254 case4BEntryMem254 (by decide))

theorem case4SourceBlock83RowsPart16 : case4RowsForBlock83Part16.all case4RowOk = true := by
  simp only [case4RowsForBlock83Part16, List.all_cons, List.all_nil, case4SourceBlock83RowsPart16Item0, Bool.true_and]

theorem case4SourceBlock83KeysPart16 :
    case4RowsForBlock83Part16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock83KeysPart16Item0 rfl)

theorem case4SourceBlock83Rows :
    case4RangeCheck case4ActualBlockRowsOK 83 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock83.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock83 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock83RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock83RowsPart0 p hp

theorem case4SourceBlock83Keys :
    case4RangeCheck case4ActualBlockKeysOK 83 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock83.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock83 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock83KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock83KeysPart0 p hp


theorem case4SourceBlock84Enum :
    case4RangeCheck case4RowBlockCheck 84 1 = true :=
  case4BoundedRows_check 84 (by decide +kernel)

private theorem case4SourceBlock84RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry155.2)))) = true := by decide +kernel

theorem case4SourceBlock84RowsPart0Item0 : case4RowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock84KeysPart0Item0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock84RowsPart0Item1 : case4RowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock84KeysPart0Item1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock84RowsPart0Item2 : case4RowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock84KeysPart0Item2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock84RowsPart0Item3 : case4RowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock84KeysPart0Item3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock84RowsPart0 : case4RowsForBlock84Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part0, List.all_cons, List.all_nil, case4SourceBlock84RowsPart0Item0, case4SourceBlock84RowsPart0Item1, case4SourceBlock84RowsPart0Item2, case4SourceBlock84RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart0 :
    case4RowsForBlock84Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart0Item0 (case4BoolAndTrue case4SourceBlock84KeysPart0Item1 (case4BoolAndTrue case4SourceBlock84KeysPart0Item2 (case4BoolAndTrue case4SourceBlock84KeysPart0Item3 rfl))))

theorem case4SourceBlock84RowsPart1Item0 : case4RowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock84KeysPart1Item0 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock84RowsPart1Item1 : case4RowOk ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock84KeysPart1Item1 : decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock84RowsPart1Item2 : case4RowOk ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock84KeysPart1Item2 : decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock84RowsPart1Item3 : case4RowOk ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock84KeysPart1Item3 : decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155 (by decide))

theorem case4SourceBlock84RowsPart1 : case4RowsForBlock84Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part1, List.all_cons, List.all_nil, case4SourceBlock84RowsPart1Item0, case4SourceBlock84RowsPart1Item1, case4SourceBlock84RowsPart1Item2, case4SourceBlock84RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart1 :
    case4RowsForBlock84Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart1Item0 (case4BoolAndTrue case4SourceBlock84KeysPart1Item1 (case4BoolAndTrue case4SourceBlock84KeysPart1Item2 (case4BoolAndTrue case4SourceBlock84KeysPart1Item3 rfl))))

private theorem case4SourceBlock84RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry156.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry159.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry161.2))) && (((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry162.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry163.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry164.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry165.2)))) = true := by decide +kernel

theorem case4SourceBlock84RowsPart2Item0 : case4RowOk ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock84KeysPart2Item0 : decide (((84,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156 (by decide))

theorem case4SourceBlock84RowsPart2Item1 : case4RowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock84KeysPart2Item1 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock84RowsPart2Item2 : case4RowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock84KeysPart2Item2 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock84RowsPart2Item3 : case4RowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock84KeysPart2Item3 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock84RowsPart2 : case4RowsForBlock84Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part2, List.all_cons, List.all_nil, case4SourceBlock84RowsPart2Item0, case4SourceBlock84RowsPart2Item1, case4SourceBlock84RowsPart2Item2, case4SourceBlock84RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart2 :
    case4RowsForBlock84Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart2Item0 (case4BoolAndTrue case4SourceBlock84KeysPart2Item1 (case4BoolAndTrue case4SourceBlock84KeysPart2Item2 (case4BoolAndTrue case4SourceBlock84KeysPart2Item3 rfl))))

theorem case4SourceBlock84RowsPart3Item0 : case4RowOk ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock84KeysPart3Item0 : decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock84RowsPart3Item1 : case4RowOk ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock84KeysPart3Item1 : decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock84RowsPart3Item2 : case4RowOk ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock84KeysPart3Item2 : decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164 (by decide))

theorem case4SourceBlock84RowsPart3Item3 : case4RowOk ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock84KeysPart3Item3 : decide (((84,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165 (by decide))

theorem case4SourceBlock84RowsPart3 : case4RowsForBlock84Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part3, List.all_cons, List.all_nil, case4SourceBlock84RowsPart3Item0, case4SourceBlock84RowsPart3Item1, case4SourceBlock84RowsPart3Item2, case4SourceBlock84RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart3 :
    case4RowsForBlock84Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart3Item0 (case4BoolAndTrue case4SourceBlock84KeysPart3Item1 (case4BoolAndTrue case4SourceBlock84KeysPart3Item2 (case4BoolAndTrue case4SourceBlock84KeysPart3Item3 rfl))))

private theorem case4SourceBlock84RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry169.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry171.2))) && (((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry172.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry175.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry176.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry177.2)))) = true := by decide +kernel

theorem case4SourceBlock84RowsPart4Item0 : case4RowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock84KeysPart4Item0 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock84RowsPart4Item1 : case4RowOk ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock84KeysPart4Item1 : decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock84RowsPart4Item2 : case4RowOk ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock84KeysPart4Item2 : decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock84RowsPart4Item3 : case4RowOk ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock84KeysPart4Item3 : decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171 (by decide))

theorem case4SourceBlock84RowsPart4 : case4RowsForBlock84Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part4, List.all_cons, List.all_nil, case4SourceBlock84RowsPart4Item0, case4SourceBlock84RowsPart4Item1, case4SourceBlock84RowsPart4Item2, case4SourceBlock84RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart4 :
    case4RowsForBlock84Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart4Item0 (case4BoolAndTrue case4SourceBlock84KeysPart4Item1 (case4BoolAndTrue case4SourceBlock84KeysPart4Item2 (case4BoolAndTrue case4SourceBlock84KeysPart4Item3 rfl))))

theorem case4SourceBlock84RowsPart5Item0 : case4RowOk ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock84KeysPart5Item0 : decide (((84,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172 (by decide))

theorem case4SourceBlock84RowsPart5Item1 : case4RowOk ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock84KeysPart5Item1 : decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock84RowsPart5Item2 : case4RowOk ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock84KeysPart5Item2 : decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176 (by decide))

theorem case4SourceBlock84RowsPart5Item3 : case4RowOk ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock84KeysPart5Item3 : decide (((84,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177 (by decide))

theorem case4SourceBlock84RowsPart5 : case4RowsForBlock84Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part5, List.all_cons, List.all_nil, case4SourceBlock84RowsPart5Item0, case4SourceBlock84RowsPart5Item1, case4SourceBlock84RowsPart5Item2, case4SourceBlock84RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart5 :
    case4RowsForBlock84Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart5Item0 (case4BoolAndTrue case4SourceBlock84KeysPart5Item1 (case4BoolAndTrue case4SourceBlock84KeysPart5Item2 (case4BoolAndTrue case4SourceBlock84KeysPart5Item3 rfl))))

private theorem case4SourceBlock84RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry180.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry184.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry185.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry186.2))) && (((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry187.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry190.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry191.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry197.2)))) = true := by decide +kernel

theorem case4SourceBlock84RowsPart6Item0 : case4RowOk ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock84KeysPart6Item0 : decide (((84,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180 (by decide))

theorem case4SourceBlock84RowsPart6Item1 : case4RowOk ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock84KeysPart6Item1 : decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock84RowsPart6Item2 : case4RowOk ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock84KeysPart6Item2 : decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185 (by decide))

theorem case4SourceBlock84RowsPart6Item3 : case4RowOk ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock84KeysPart6Item3 : decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186 (by decide))

theorem case4SourceBlock84RowsPart6 : case4RowsForBlock84Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part6, List.all_cons, List.all_nil, case4SourceBlock84RowsPart6Item0, case4SourceBlock84RowsPart6Item1, case4SourceBlock84RowsPart6Item2, case4SourceBlock84RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart6 :
    case4RowsForBlock84Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart6Item0 (case4BoolAndTrue case4SourceBlock84KeysPart6Item1 (case4BoolAndTrue case4SourceBlock84KeysPart6Item2 (case4BoolAndTrue case4SourceBlock84KeysPart6Item3 rfl))))

theorem case4SourceBlock84RowsPart7Item0 : case4RowOk ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry187 case4BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock84KeysPart7Item0 : decide (((84,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry187 case4BEntryMem187 (by decide))

theorem case4SourceBlock84RowsPart7Item1 : case4RowOk ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock84KeysPart7Item1 : decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190 (by decide))

theorem case4SourceBlock84RowsPart7Item2 : case4RowOk ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry191 case4BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock84KeysPart7Item2 : decide (((84,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry191 case4BEntryMem191 (by decide))

theorem case4SourceBlock84RowsPart7Item3 : case4RowOk ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock84KeysPart7Item3 : decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197 (by decide))

theorem case4SourceBlock84RowsPart7 : case4RowsForBlock84Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part7, List.all_cons, List.all_nil, case4SourceBlock84RowsPart7Item0, case4SourceBlock84RowsPart7Item1, case4SourceBlock84RowsPart7Item2, case4SourceBlock84RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart7 :
    case4RowsForBlock84Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart7Item0 (case4BoolAndTrue case4SourceBlock84KeysPart7Item1 (case4BoolAndTrue case4SourceBlock84KeysPart7Item2 (case4BoolAndTrue case4SourceBlock84KeysPart7Item3 rfl))))

private theorem case4SourceBlock84RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry198.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry210.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry212.2))) && (((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry213.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry214.2)) && ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock84RowsPart8Item0 : case4RowOk ((84,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock84KeysPart8Item0 : decide (((84,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198 (by decide))

theorem case4SourceBlock84RowsPart8Item1 : case4RowOk ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock84KeysPart8Item1 : decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock84RowsPart8Item2 : case4RowOk ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock84KeysPart8Item2 : decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock84RowsPart8Item3 : case4RowOk ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock84KeysPart8Item3 : decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock84RowsPart8 : case4RowsForBlock84Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part8, List.all_cons, List.all_nil, case4SourceBlock84RowsPart8Item0, case4SourceBlock84RowsPart8Item1, case4SourceBlock84RowsPart8Item2, case4SourceBlock84RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart8 :
    case4RowsForBlock84Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart8Item0 (case4BoolAndTrue case4SourceBlock84KeysPart8Item1 (case4BoolAndTrue case4SourceBlock84KeysPart8Item2 (case4BoolAndTrue case4SourceBlock84KeysPart8Item3 rfl))))

theorem case4SourceBlock84RowsPart9Item0 : case4RowOk ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock84KeysPart9Item0 : decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock84RowsPart9Item1 : case4RowOk ((84,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock84KeysPart9Item1 : decide (((84,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock84RowsPart9Item2 : case4RowOk ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock84KeysPart9Item2 : decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock84RowsPart9Item3 : case4RowOk ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock84RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock84KeysPart9Item3 : decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock84RowsPart9 : case4RowsForBlock84Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part9, List.all_cons, List.all_nil, case4SourceBlock84RowsPart9Item0, case4SourceBlock84RowsPart9Item1, case4SourceBlock84RowsPart9Item2, case4SourceBlock84RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock84KeysPart9 :
    case4RowsForBlock84Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart9Item0 (case4BoolAndTrue case4SourceBlock84KeysPart9Item1 (case4BoolAndTrue case4SourceBlock84KeysPart9Item2 (case4BoolAndTrue case4SourceBlock84KeysPart9Item3 rfl))))

private theorem case4SourceBlock84RowsPart10Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 84) case4BEntry222.2)) = true := by decide +kernel

theorem case4SourceBlock84RowsPart10Item0 : case4RowOk ((84,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock84RowsPart10Item0_batch).1)
theorem case4SourceBlock84KeysPart10Item0 : decide (((84,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock84RowsPart10Item1 : case4RowOk ((84,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((84,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock84RowsPart10Item0_batch).2)
theorem case4SourceBlock84KeysPart10Item1 : decide (((84,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((84,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock84RowsPart10 : case4RowsForBlock84Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock84Part10, List.all_cons, List.all_nil, case4SourceBlock84RowsPart10Item0, case4SourceBlock84RowsPart10Item1, Bool.true_and]

theorem case4SourceBlock84KeysPart10 :
    case4RowsForBlock84Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock84KeysPart10Item0 (case4BoolAndTrue case4SourceBlock84KeysPart10Item1 rfl))

theorem case4SourceBlock84Rows :
    case4RangeCheck case4ActualBlockRowsOK 84 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock84.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock84RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock84RowsPart0 p hp

theorem case4SourceBlock84Keys :
    case4RangeCheck case4ActualBlockKeysOK 84 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock84.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock84KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock84KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
