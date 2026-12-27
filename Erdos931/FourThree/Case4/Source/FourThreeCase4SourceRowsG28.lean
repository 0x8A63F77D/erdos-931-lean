module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock94Enum :
    case4RangeCheck case4RowBlockCheck 94 1 = true :=
  case4BoundedRows_check 94 (by decide +kernel)

private theorem case4SourceBlock94RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry228.2)))) = true := by decide +kernel

theorem case4SourceBlock94RowsPart0Item0 : case4RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock94KeysPart0Item0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock94RowsPart0Item1 : case4RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock94KeysPart0Item1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock94RowsPart0Item2 : case4RowOk ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock94KeysPart0Item2 : decide (((94,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock94RowsPart0Item3 : case4RowOk ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock94KeysPart0Item3 : decide (((94,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock94RowsPart0 : case4RowsForBlock94Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock94Part0, List.all_cons, List.all_nil, case4SourceBlock94RowsPart0Item0, case4SourceBlock94RowsPart0Item1, case4SourceBlock94RowsPart0Item2, case4SourceBlock94RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock94KeysPart0 :
    case4RowsForBlock94Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock94KeysPart0Item0 (case4BoolAndTrue case4SourceBlock94KeysPart0Item1 (case4BoolAndTrue case4SourceBlock94KeysPart0Item2 (case4BoolAndTrue case4SourceBlock94KeysPart0Item3 rfl))))

theorem case4SourceBlock94RowsPart1Item0 : case4RowOk ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock94KeysPart1Item0 : decide (((94,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock94RowsPart1Item1 : case4RowOk ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock94KeysPart1Item1 : decide (((94,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock94RowsPart1Item2 : case4RowOk ((94,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock94KeysPart1Item2 : decide (((94,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock94RowsPart1Item3 : case4RowOk ((94,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock94KeysPart1Item3 : decide (((94,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock94RowsPart1 : case4RowsForBlock94Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock94Part1, List.all_cons, List.all_nil, case4SourceBlock94RowsPart1Item0, case4SourceBlock94RowsPart1Item1, case4SourceBlock94RowsPart1Item2, case4SourceBlock94RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock94KeysPart1 :
    case4RowsForBlock94Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock94KeysPart1Item0 (case4BoolAndTrue case4SourceBlock94KeysPart1Item1 (case4BoolAndTrue case4SourceBlock94KeysPart1Item2 (case4BoolAndTrue case4SourceBlock94KeysPart1Item3 rfl))))

private theorem case4SourceBlock94RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry218.2)) && ((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry220.2))) && (((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry221.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry229.2)) && ((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry223.2)))) = true := by decide +kernel

theorem case4SourceBlock94RowsPart2Item0 : case4RowOk ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock94KeysPart2Item0 : decide (((94,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock94RowsPart2Item1 : case4RowOk ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock94KeysPart2Item1 : decide (((94,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock94RowsPart2Item2 : case4RowOk ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock94KeysPart2Item2 : decide (((94,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock94RowsPart2Item3 : case4RowOk ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock94KeysPart2Item3 : decide (((94,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock94RowsPart2 : case4RowsForBlock94Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock94Part2, List.all_cons, List.all_nil, case4SourceBlock94RowsPart2Item0, case4SourceBlock94RowsPart2Item1, case4SourceBlock94RowsPart2Item2, case4SourceBlock94RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock94KeysPart2 :
    case4RowsForBlock94Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock94KeysPart2Item0 (case4BoolAndTrue case4SourceBlock94KeysPart2Item1 (case4BoolAndTrue case4SourceBlock94KeysPart2Item2 (case4BoolAndTrue case4SourceBlock94KeysPart2Item3 rfl))))

theorem case4SourceBlock94RowsPart3Item0 : case4RowOk ((94,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock94KeysPart3Item0 : decide (((94,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock94RowsPart3Item1 : case4RowOk ((94,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock94KeysPart3Item1 : decide (((94,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock94RowsPart3Item2 : case4RowOk ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock94KeysPart3Item2 : decide (((94,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock94RowsPart3Item3 : case4RowOk ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock94KeysPart3Item3 : decide (((94,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock94RowsPart3 : case4RowsForBlock94Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock94Part3, List.all_cons, List.all_nil, case4SourceBlock94RowsPart3Item0, case4SourceBlock94RowsPart3Item1, case4SourceBlock94RowsPart3Item2, case4SourceBlock94RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock94KeysPart3 :
    case4RowsForBlock94Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock94KeysPart3Item0 (case4BoolAndTrue case4SourceBlock94KeysPart3Item1 (case4BoolAndTrue case4SourceBlock94KeysPart3Item2 (case4BoolAndTrue case4SourceBlock94KeysPart3Item3 rfl))))

private theorem case4SourceBlock94RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry230.2)) && ((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry225.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry231.2))) && (((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry239.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry240.2)) && ((sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry248.2) && (sparseRow (case4LookupBlock case4BlockCache 94) case4BEntry250.2)))) = true := by decide +kernel

theorem case4SourceBlock94RowsPart4Item0 : case4RowOk ((94,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock94KeysPart4Item0 : decide (((94,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock94RowsPart4Item1 : case4RowOk ((94,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock94KeysPart4Item1 : decide (((94,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock94RowsPart4Item2 : case4RowOk ((94,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock94KeysPart4Item2 : decide (((94,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock94RowsPart4Item3 : case4RowOk ((94,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock94KeysPart4Item3 : decide (((94,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock94RowsPart4 : case4RowsForBlock94Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock94Part4, List.all_cons, List.all_nil, case4SourceBlock94RowsPart4Item0, case4SourceBlock94RowsPart4Item1, case4SourceBlock94RowsPart4Item2, case4SourceBlock94RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock94KeysPart4 :
    case4RowsForBlock94Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock94KeysPart4Item0 (case4BoolAndTrue case4SourceBlock94KeysPart4Item1 (case4BoolAndTrue case4SourceBlock94KeysPart4Item2 (case4BoolAndTrue case4SourceBlock94KeysPart4Item3 rfl))))

theorem case4SourceBlock94RowsPart5Item0 : case4RowOk ((94,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock94KeysPart5Item0 : decide (((94,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock94RowsPart5Item1 : case4RowOk ((94,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock94KeysPart5Item1 : decide (((94,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock94RowsPart5Item2 : case4RowOk ((94,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock94KeysPart5Item2 : decide (((94,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock94RowsPart5Item3 : case4RowOk ((94,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((94,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock94RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock94KeysPart5Item3 : decide (((94,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((94,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock94RowsPart5 : case4RowsForBlock94Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock94Part5, List.all_cons, List.all_nil, case4SourceBlock94RowsPart5Item0, case4SourceBlock94RowsPart5Item1, case4SourceBlock94RowsPart5Item2, case4SourceBlock94RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock94KeysPart5 :
    case4RowsForBlock94Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((94,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock94KeysPart5Item0 (case4BoolAndTrue case4SourceBlock94KeysPart5Item1 (case4BoolAndTrue case4SourceBlock94KeysPart5Item2 (case4BoolAndTrue case4SourceBlock94KeysPart5Item3 rfl))))

theorem case4SourceBlock94Rows :
    case4RangeCheck case4ActualBlockRowsOK 94 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock94.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock94 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock94RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock94RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock94RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock94RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock94RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock94RowsPart0 p hp

theorem case4SourceBlock94Keys :
    case4RangeCheck case4ActualBlockKeysOK 94 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock94.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock94 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock94KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock94KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock94KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock94KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock94KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock94KeysPart0 p hp


theorem case4SourceBlock95Enum :
    case4RangeCheck case4RowBlockCheck 95 1 = true :=
  case4BoundedRows_check 95 (by decide +kernel)

private theorem case4SourceBlock95RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry228.2)))) = true := by decide +kernel

theorem case4SourceBlock95RowsPart0Item0 : case4RowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock95KeysPart0Item0 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock95RowsPart0Item1 : case4RowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock95KeysPart0Item1 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock95RowsPart0Item2 : case4RowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock95KeysPart0Item2 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock95RowsPart0Item3 : case4RowOk ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock95KeysPart0Item3 : decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock95RowsPart0 : case4RowsForBlock95Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part0, List.all_cons, List.all_nil, case4SourceBlock95RowsPart0Item0, case4SourceBlock95RowsPart0Item1, case4SourceBlock95RowsPart0Item2, case4SourceBlock95RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart0 :
    case4RowsForBlock95Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart0Item0 (case4BoolAndTrue case4SourceBlock95KeysPart0Item1 (case4BoolAndTrue case4SourceBlock95KeysPart0Item2 (case4BoolAndTrue case4SourceBlock95KeysPart0Item3 rfl))))

theorem case4SourceBlock95RowsPart1Item0 : case4RowOk ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock95KeysPart1Item0 : decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock95RowsPart1Item1 : case4RowOk ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock95KeysPart1Item1 : decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock95RowsPart1Item2 : case4RowOk ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock95KeysPart1Item2 : decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock95RowsPart1Item3 : case4RowOk ((95,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock95KeysPart1Item3 : decide (((95,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock95RowsPart1 : case4RowsForBlock95Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part1, List.all_cons, List.all_nil, case4SourceBlock95RowsPart1Item0, case4SourceBlock95RowsPart1Item1, case4SourceBlock95RowsPart1Item2, case4SourceBlock95RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart1 :
    case4RowsForBlock95Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart1Item0 (case4BoolAndTrue case4SourceBlock95KeysPart1Item1 (case4BoolAndTrue case4SourceBlock95KeysPart1Item2 (case4BoolAndTrue case4SourceBlock95KeysPart1Item3 rfl))))

private theorem case4SourceBlock95RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry234.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry219.2))) && (((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry221.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry229.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry235.2)))) = true := by decide +kernel

theorem case4SourceBlock95RowsPart2Item0 : case4RowOk ((95,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock95KeysPart2Item0 : decide (((95,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234 (by decide))

theorem case4SourceBlock95RowsPart2Item1 : case4RowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock95KeysPart2Item1 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock95RowsPart2Item2 : case4RowOk ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock95KeysPart2Item2 : decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock95RowsPart2Item3 : case4RowOk ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock95KeysPart2Item3 : decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock95RowsPart2 : case4RowsForBlock95Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part2, List.all_cons, List.all_nil, case4SourceBlock95RowsPart2Item0, case4SourceBlock95RowsPart2Item1, case4SourceBlock95RowsPart2Item2, case4SourceBlock95RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart2 :
    case4RowsForBlock95Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart2Item0 (case4BoolAndTrue case4SourceBlock95KeysPart2Item1 (case4BoolAndTrue case4SourceBlock95KeysPart2Item2 (case4BoolAndTrue case4SourceBlock95KeysPart2Item3 rfl))))

theorem case4SourceBlock95RowsPart3Item0 : case4RowOk ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock95KeysPart3Item0 : decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock95RowsPart3Item1 : case4RowOk ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock95KeysPart3Item1 : decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock95RowsPart3Item2 : case4RowOk ((95,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock95KeysPart3Item2 : decide (((95,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock95RowsPart3Item3 : case4RowOk ((95,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock95KeysPart3Item3 : decide (((95,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235 (by decide))

theorem case4SourceBlock95RowsPart3 : case4RowsForBlock95Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part3, List.all_cons, List.all_nil, case4SourceBlock95RowsPart3Item0, case4SourceBlock95RowsPart3Item1, case4SourceBlock95RowsPart3Item2, case4SourceBlock95RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart3 :
    case4RowsForBlock95Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart3Item0 (case4BoolAndTrue case4SourceBlock95KeysPart3Item1 (case4BoolAndTrue case4SourceBlock95KeysPart3Item2 (case4BoolAndTrue case4SourceBlock95KeysPart3Item3 rfl))))

private theorem case4SourceBlock95RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry223.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry230.2))) && (((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry236.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry225.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry231.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry237.2)))) = true := by decide +kernel

theorem case4SourceBlock95RowsPart4Item0 : case4RowOk ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock95KeysPart4Item0 : decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock95RowsPart4Item1 : case4RowOk ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock95KeysPart4Item1 : decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock95RowsPart4Item2 : case4RowOk ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock95KeysPart4Item2 : decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock95RowsPart4Item3 : case4RowOk ((95,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock95KeysPart4Item3 : decide (((95,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock95RowsPart4 : case4RowsForBlock95Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part4, List.all_cons, List.all_nil, case4SourceBlock95RowsPart4Item0, case4SourceBlock95RowsPart4Item1, case4SourceBlock95RowsPart4Item2, case4SourceBlock95RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart4 :
    case4RowsForBlock95Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart4Item0 (case4BoolAndTrue case4SourceBlock95KeysPart4Item1 (case4BoolAndTrue case4SourceBlock95KeysPart4Item2 (case4BoolAndTrue case4SourceBlock95KeysPart4Item3 rfl))))

theorem case4SourceBlock95RowsPart5Item0 : case4RowOk ((95,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock95KeysPart5Item0 : decide (((95,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236 (by decide))

theorem case4SourceBlock95RowsPart5Item1 : case4RowOk ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock95KeysPart5Item1 : decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock95RowsPart5Item2 : case4RowOk ((95,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock95KeysPart5Item2 : decide (((95,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock95RowsPart5Item3 : case4RowOk ((95,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock95KeysPart5Item3 : decide (((95,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237 (by decide))

theorem case4SourceBlock95RowsPart5 : case4RowsForBlock95Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part5, List.all_cons, List.all_nil, case4SourceBlock95RowsPart5Item0, case4SourceBlock95RowsPart5Item1, case4SourceBlock95RowsPart5Item2, case4SourceBlock95RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart5 :
    case4RowsForBlock95Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart5Item0 (case4BoolAndTrue case4SourceBlock95KeysPart5Item1 (case4BoolAndTrue case4SourceBlock95KeysPart5Item2 (case4BoolAndTrue case4SourceBlock95KeysPart5Item3 rfl))))

private theorem case4SourceBlock95RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry238.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry239.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry240.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry248.2))) && (((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry249.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry261.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry250.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry251.2)))) = true := by decide +kernel

theorem case4SourceBlock95RowsPart6Item0 : case4RowOk ((95,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock95KeysPart6Item0 : decide (((95,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238 (by decide))

theorem case4SourceBlock95RowsPart6Item1 : case4RowOk ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock95KeysPart6Item1 : decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock95RowsPart6Item2 : case4RowOk ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock95KeysPart6Item2 : decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock95RowsPart6Item3 : case4RowOk ((95,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock95KeysPart6Item3 : decide (((95,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock95RowsPart6 : case4RowsForBlock95Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part6, List.all_cons, List.all_nil, case4SourceBlock95RowsPart6Item0, case4SourceBlock95RowsPart6Item1, case4SourceBlock95RowsPart6Item2, case4SourceBlock95RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart6 :
    case4RowsForBlock95Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart6Item0 (case4BoolAndTrue case4SourceBlock95KeysPart6Item1 (case4BoolAndTrue case4SourceBlock95KeysPart6Item2 (case4BoolAndTrue case4SourceBlock95KeysPart6Item3 rfl))))

theorem case4SourceBlock95RowsPart7Item0 : case4RowOk ((95,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock95KeysPart7Item0 : decide (((95,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249 (by decide))

theorem case4SourceBlock95RowsPart7Item1 : case4RowOk ((95,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock95KeysPart7Item1 : decide (((95,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261 (by decide))

theorem case4SourceBlock95RowsPart7Item2 : case4RowOk ((95,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock95KeysPart7Item2 : decide (((95,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock95RowsPart7Item3 : case4RowOk ((95,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock95KeysPart7Item3 : decide (((95,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251 (by decide))

theorem case4SourceBlock95RowsPart7 : case4RowsForBlock95Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part7, List.all_cons, List.all_nil, case4SourceBlock95RowsPart7Item0, case4SourceBlock95RowsPart7Item1, case4SourceBlock95RowsPart7Item2, case4SourceBlock95RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart7 :
    case4RowsForBlock95Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart7Item0 (case4BoolAndTrue case4SourceBlock95KeysPart7Item1 (case4BoolAndTrue case4SourceBlock95KeysPart7Item2 (case4BoolAndTrue case4SourceBlock95KeysPart7Item3 rfl))))

private theorem case4SourceBlock95RowsPart8Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry263.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry265.2)) && ((sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry267.2) && (sparseRow (case4LookupBlock case4BlockCache 95) case4BEntry226.2))) = true := by decide +kernel

theorem case4SourceBlock95RowsPart8Item0 : case4RowOk ((95,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart8Item0_batch).1).1)
theorem case4SourceBlock95KeysPart8Item0 : decide (((95,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263 (by decide))

theorem case4SourceBlock95RowsPart8Item1 : case4RowOk ((95,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart8Item0_batch).1).2)
theorem case4SourceBlock95KeysPart8Item1 : decide (((95,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265 (by decide))

theorem case4SourceBlock95RowsPart8Item2 : case4RowOk ((95,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry267 case4BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart8Item0_batch).2).1)
theorem case4SourceBlock95KeysPart8Item2 : decide (((95,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry267 case4BEntryMem267 (by decide))

theorem case4SourceBlock95RowsPart8Item3 : case4RowOk ((95,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((95,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock95RowsPart8Item0_batch).2).2)
theorem case4SourceBlock95KeysPart8Item3 : decide (((95,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((95,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock95RowsPart8 : case4RowsForBlock95Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock95Part8, List.all_cons, List.all_nil, case4SourceBlock95RowsPart8Item0, case4SourceBlock95RowsPart8Item1, case4SourceBlock95RowsPart8Item2, case4SourceBlock95RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock95KeysPart8 :
    case4RowsForBlock95Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((95,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock95KeysPart8Item0 (case4BoolAndTrue case4SourceBlock95KeysPart8Item1 (case4BoolAndTrue case4SourceBlock95KeysPart8Item2 (case4BoolAndTrue case4SourceBlock95KeysPart8Item3 rfl))))

theorem case4SourceBlock95Rows :
    case4RangeCheck case4ActualBlockRowsOK 95 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock95.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock95 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock95RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock95RowsPart0 p hp

theorem case4SourceBlock95Keys :
    case4RangeCheck case4ActualBlockKeysOK 95 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock95.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock95 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock95KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock95KeysPart0 p hp


theorem case4SourceBlock96Enum :
    case4RangeCheck case4RowBlockCheck 96 1 = true :=
  case4BoundedRows_check 96 (by decide +kernel)

private theorem case4SourceBlock96RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry159.2)))) = true := by decide +kernel

theorem case4SourceBlock96RowsPart0Item0 : case4RowOk ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock96KeysPart0Item0 : decide (((96,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock96RowsPart0Item1 : case4RowOk ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock96KeysPart0Item1 : decide (((96,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock96RowsPart0Item2 : case4RowOk ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock96KeysPart0Item2 : decide (((96,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock96RowsPart0Item3 : case4RowOk ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock96KeysPart0Item3 : decide (((96,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock96RowsPart0 : case4RowsForBlock96Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock96Part0, List.all_cons, List.all_nil, case4SourceBlock96RowsPart0Item0, case4SourceBlock96RowsPart0Item1, case4SourceBlock96RowsPart0Item2, case4SourceBlock96RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock96KeysPart0 :
    case4RowsForBlock96Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock96KeysPart0Item0 (case4BoolAndTrue case4SourceBlock96KeysPart0Item1 (case4BoolAndTrue case4SourceBlock96KeysPart0Item2 (case4BoolAndTrue case4SourceBlock96KeysPart0Item3 rfl))))

theorem case4SourceBlock96RowsPart1Item0 : case4RowOk ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock96KeysPart1Item0 : decide (((96,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock96RowsPart1Item1 : case4RowOk ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock96KeysPart1Item1 : decide (((96,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock96RowsPart1Item2 : case4RowOk ((96,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock96KeysPart1Item2 : decide (((96,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock96RowsPart1Item3 : case4RowOk ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock96KeysPart1Item3 : decide (((96,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock96RowsPart1 : case4RowsForBlock96Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock96Part1, List.all_cons, List.all_nil, case4SourceBlock96RowsPart1Item0, case4SourceBlock96RowsPart1Item1, case4SourceBlock96RowsPart1Item2, case4SourceBlock96RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock96KeysPart1 :
    case4RowsForBlock96Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock96KeysPart1Item0 (case4BoolAndTrue case4SourceBlock96KeysPart1Item1 (case4BoolAndTrue case4SourceBlock96KeysPart1Item2 (case4BoolAndTrue case4SourceBlock96KeysPart1Item3 rfl))))

private theorem case4SourceBlock96RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry161.2)) && ((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry162.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry163.2))) && (((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry169.2)) && ((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry175.2)))) = true := by decide +kernel

theorem case4SourceBlock96RowsPart2Item0 : case4RowOk ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock96KeysPart2Item0 : decide (((96,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock96RowsPart2Item1 : case4RowOk ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock96KeysPart2Item1 : decide (((96,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock96RowsPart2Item2 : case4RowOk ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock96KeysPart2Item2 : decide (((96,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock96RowsPart2Item3 : case4RowOk ((96,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock96KeysPart2Item3 : decide (((96,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock96RowsPart2 : case4RowsForBlock96Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock96Part2, List.all_cons, List.all_nil, case4SourceBlock96RowsPart2Item0, case4SourceBlock96RowsPart2Item1, case4SourceBlock96RowsPart2Item2, case4SourceBlock96RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock96KeysPart2 :
    case4RowsForBlock96Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock96KeysPart2Item0 (case4BoolAndTrue case4SourceBlock96KeysPart2Item1 (case4BoolAndTrue case4SourceBlock96KeysPart2Item2 (case4BoolAndTrue case4SourceBlock96KeysPart2Item3 rfl))))

theorem case4SourceBlock96RowsPart3Item0 : case4RowOk ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock96KeysPart3Item0 : decide (((96,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock96RowsPart3Item1 : case4RowOk ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock96KeysPart3Item1 : decide (((96,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock96RowsPart3Item2 : case4RowOk ((96,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock96KeysPart3Item2 : decide (((96,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock96RowsPart3Item3 : case4RowOk ((96,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock96KeysPart3Item3 : decide (((96,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock96RowsPart3 : case4RowsForBlock96Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock96Part3, List.all_cons, List.all_nil, case4SourceBlock96RowsPart3Item0, case4SourceBlock96RowsPart3Item1, case4SourceBlock96RowsPart3Item2, case4SourceBlock96RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock96KeysPart3 :
    case4RowsForBlock96Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock96KeysPart3Item0 (case4BoolAndTrue case4SourceBlock96KeysPart3Item1 (case4BoolAndTrue case4SourceBlock96KeysPart3Item2 (case4BoolAndTrue case4SourceBlock96KeysPart3Item3 rfl))))

private theorem case4SourceBlock96RowsPart4Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry184.2) && ((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry185.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry210.2))) && ((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry211.2) && ((sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 96) case4BEntry217.2)))) = true := by decide +kernel

theorem case4SourceBlock96RowsPart4Item0 : case4RowOk ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart4Item0_batch).1).1)
theorem case4SourceBlock96KeysPart4Item0 : decide (((96,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock96RowsPart4Item1 : case4RowOk ((96,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock96KeysPart4Item1 : decide (((96,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185 (by decide))

theorem case4SourceBlock96RowsPart4Item2 : case4RowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock96KeysPart4Item2 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock96RowsPart4Item3 : case4RowOk ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart4Item0_batch).2).1)
theorem case4SourceBlock96KeysPart4Item3 : decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock96RowsPart4 : case4RowsForBlock96Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock96Part4, List.all_cons, List.all_nil, case4SourceBlock96RowsPart4Item0, case4SourceBlock96RowsPart4Item1, case4SourceBlock96RowsPart4Item2, case4SourceBlock96RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock96KeysPart4 :
    case4RowsForBlock96Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock96KeysPart4Item0 (case4BoolAndTrue case4SourceBlock96KeysPart4Item1 (case4BoolAndTrue case4SourceBlock96KeysPart4Item2 (case4BoolAndTrue case4SourceBlock96KeysPart4Item3 rfl))))

theorem case4SourceBlock96RowsPart5Item0 : case4RowOk ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock96KeysPart5Item0 : decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock96RowsPart5Item1 : case4RowOk ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock96RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock96KeysPart5Item1 : decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock96RowsPart5 : case4RowsForBlock96Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock96Part5, List.all_cons, List.all_nil, case4SourceBlock96RowsPart5Item0, case4SourceBlock96RowsPart5Item1, Bool.true_and]

theorem case4SourceBlock96KeysPart5 :
    case4RowsForBlock96Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock96KeysPart5Item0 (case4BoolAndTrue case4SourceBlock96KeysPart5Item1 rfl))

theorem case4SourceBlock96Rows :
    case4RangeCheck case4ActualBlockRowsOK 96 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock96.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock96 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock96RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock96RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock96RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock96RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock96RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock96RowsPart0 p hp

theorem case4SourceBlock96Keys :
    case4RangeCheck case4ActualBlockKeysOK 96 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock96.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock96 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock96KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock96KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock96KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock96KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock96KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock96KeysPart0 p hp


theorem case4SourceBlock97Enum :
    case4RangeCheck case4RowBlockCheck 97 1 = true :=
  case4BoundedRows_check 97 (by decide +kernel)

private theorem case4SourceBlock97RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry159.2)) && ((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry161.2)))) = true := by decide +kernel

theorem case4SourceBlock97RowsPart0Item0 : case4RowOk ((97,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock97KeysPart0Item0 : decide (((97,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock97RowsPart0Item1 : case4RowOk ((97,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock97KeysPart0Item1 : decide (((97,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock97RowsPart0Item2 : case4RowOk ((97,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock97KeysPart0Item2 : decide (((97,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock97RowsPart0Item3 : case4RowOk ((97,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock97KeysPart0Item3 : decide (((97,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock97RowsPart0 : case4RowsForBlock97Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock97Part0, List.all_cons, List.all_nil, case4SourceBlock97RowsPart0Item0, case4SourceBlock97RowsPart0Item1, case4SourceBlock97RowsPart0Item2, case4SourceBlock97RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock97KeysPart0 :
    case4RowsForBlock97Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock97KeysPart0Item0 (case4BoolAndTrue case4SourceBlock97KeysPart0Item1 (case4BoolAndTrue case4SourceBlock97KeysPart0Item2 (case4BoolAndTrue case4SourceBlock97KeysPart0Item3 rfl))))

theorem case4SourceBlock97RowsPart1Item0 : case4RowOk ((97,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock97KeysPart1Item0 : decide (((97,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock97RowsPart1Item1 : case4RowOk ((97,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock97KeysPart1Item1 : decide (((97,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock97RowsPart1Item2 : case4RowOk ((97,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock97KeysPart1Item2 : decide (((97,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock97RowsPart1Item3 : case4RowOk ((97,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock97KeysPart1Item3 : decide (((97,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock97RowsPart1 : case4RowsForBlock97Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock97Part1, List.all_cons, List.all_nil, case4SourceBlock97RowsPart1Item0, case4SourceBlock97RowsPart1Item1, case4SourceBlock97RowsPart1Item2, case4SourceBlock97RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock97KeysPart1 :
    case4RowsForBlock97Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock97KeysPart1Item0 (case4BoolAndTrue case4SourceBlock97KeysPart1Item1 (case4BoolAndTrue case4SourceBlock97KeysPart1Item2 (case4BoolAndTrue case4SourceBlock97KeysPart1Item3 rfl))))

private theorem case4SourceBlock97RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry168.2) && ((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry211.2))) && (((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 97) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock97RowsPart2Item0 : case4RowOk ((97,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart2Item0_batch).1).1)
theorem case4SourceBlock97KeysPart2Item0 : decide (((97,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock97RowsPart2Item1 : case4RowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock97KeysPart2Item1 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock97RowsPart2Item2 : case4RowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock97KeysPart2Item2 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock97RowsPart2Item3 : case4RowOk ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock97KeysPart2Item3 : decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock97RowsPart2 : case4RowsForBlock97Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock97Part2, List.all_cons, List.all_nil, case4SourceBlock97RowsPart2Item0, case4SourceBlock97RowsPart2Item1, case4SourceBlock97RowsPart2Item2, case4SourceBlock97RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock97KeysPart2 :
    case4RowsForBlock97Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock97KeysPart2Item0 (case4BoolAndTrue case4SourceBlock97KeysPart2Item1 (case4BoolAndTrue case4SourceBlock97KeysPart2Item2 (case4BoolAndTrue case4SourceBlock97KeysPart2Item3 rfl))))

theorem case4SourceBlock97RowsPart3Item0 : case4RowOk ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock97KeysPart3Item0 : decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock97RowsPart3Item1 : case4RowOk ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock97KeysPart3Item1 : decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock97RowsPart3Item2 : case4RowOk ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock97RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock97KeysPart3Item2 : decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock97RowsPart3 : case4RowsForBlock97Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock97Part3, List.all_cons, List.all_nil, case4SourceBlock97RowsPart3Item0, case4SourceBlock97RowsPart3Item1, case4SourceBlock97RowsPart3Item2, Bool.true_and]

theorem case4SourceBlock97KeysPart3 :
    case4RowsForBlock97Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock97KeysPart3Item0 (case4BoolAndTrue case4SourceBlock97KeysPart3Item1 (case4BoolAndTrue case4SourceBlock97KeysPart3Item2 rfl)))

theorem case4SourceBlock97Rows :
    case4RangeCheck case4ActualBlockRowsOK 97 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock97.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock97 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock97RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock97RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock97RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock97RowsPart0 p hp

theorem case4SourceBlock97Keys :
    case4RangeCheck case4ActualBlockKeysOK 97 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock97.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock97 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock97KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock97KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock97KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock97KeysPart0 p hp


theorem case4SourceBlock98Enum :
    case4RangeCheck case4RowBlockCheck 98 1 = true :=
  case4BoundedRows_check 98 (by decide +kernel)

private theorem case4SourceBlock98RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry159.2))) && (((sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry213.2)))) = true := by decide +kernel

theorem case4SourceBlock98RowsPart0Item0 : case4RowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock98KeysPart0Item0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock98RowsPart0Item1 : case4RowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock98KeysPart0Item1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock98RowsPart0Item2 : case4RowOk ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock98KeysPart0Item2 : decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock98RowsPart0Item3 : case4RowOk ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock98KeysPart0Item3 : decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock98RowsPart0 : case4RowsForBlock98Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock98Part0, List.all_cons, List.all_nil, case4SourceBlock98RowsPart0Item0, case4SourceBlock98RowsPart0Item1, case4SourceBlock98RowsPart0Item2, case4SourceBlock98RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock98KeysPart0 :
    case4RowsForBlock98Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock98KeysPart0Item0 (case4BoolAndTrue case4SourceBlock98KeysPart0Item1 (case4BoolAndTrue case4SourceBlock98KeysPart0Item2 (case4BoolAndTrue case4SourceBlock98KeysPart0Item3 rfl))))

theorem case4SourceBlock98RowsPart1Item0 : case4RowOk ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock98KeysPart1Item0 : decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock98RowsPart1Item1 : case4RowOk ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock98KeysPart1Item1 : decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock98RowsPart1Item2 : case4RowOk ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock98KeysPart1Item2 : decide (((98,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock98RowsPart1Item3 : case4RowOk ((98,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock98KeysPart1Item3 : decide (((98,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock98RowsPart1 : case4RowsForBlock98Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock98Part1, List.all_cons, List.all_nil, case4SourceBlock98RowsPart1Item0, case4SourceBlock98RowsPart1Item1, case4SourceBlock98RowsPart1Item2, case4SourceBlock98RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock98KeysPart1 :
    case4RowsForBlock98Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock98KeysPart1Item0 (case4BoolAndTrue case4SourceBlock98KeysPart1Item1 (case4BoolAndTrue case4SourceBlock98KeysPart1Item2 (case4BoolAndTrue case4SourceBlock98KeysPart1Item3 rfl))))

private theorem case4SourceBlock98RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry218.2) && ((sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 98) case4BEntry222.2)))) = true := by decide +kernel

theorem case4SourceBlock98RowsPart2Item0 : case4RowOk ((98,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart2Item0_batch).1).1)
theorem case4SourceBlock98KeysPart2Item0 : decide (((98,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock98RowsPart2Item1 : case4RowOk ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart2Item0_batch).1).2)
theorem case4SourceBlock98KeysPart2Item1 : decide (((98,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock98RowsPart2Item2 : case4RowOk ((98,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart2Item0_batch).2).1)
theorem case4SourceBlock98KeysPart2Item2 : decide (((98,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock98RowsPart2Item3 : case4RowOk ((98,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock98KeysPart2Item3 : decide (((98,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock98RowsPart2 : case4RowsForBlock98Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock98Part2, List.all_cons, List.all_nil, case4SourceBlock98RowsPart2Item0, case4SourceBlock98RowsPart2Item1, case4SourceBlock98RowsPart2Item2, case4SourceBlock98RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock98KeysPart2 :
    case4RowsForBlock98Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock98KeysPart2Item0 (case4BoolAndTrue case4SourceBlock98KeysPart2Item1 (case4BoolAndTrue case4SourceBlock98KeysPart2Item2 (case4BoolAndTrue case4SourceBlock98KeysPart2Item3 rfl))))

theorem case4SourceBlock98RowsPart3Item0 : case4RowOk ((98,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((98,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock98RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock98KeysPart3Item0 : decide (((98,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((98,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock98RowsPart3 : case4RowsForBlock98Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock98Part3, List.all_cons, List.all_nil, case4SourceBlock98RowsPart3Item0, Bool.true_and]

theorem case4SourceBlock98KeysPart3 :
    case4RowsForBlock98Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock98KeysPart3Item0 rfl)

theorem case4SourceBlock98Rows :
    case4RangeCheck case4ActualBlockRowsOK 98 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock98.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock98 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock98RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock98RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock98RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock98RowsPart0 p hp

theorem case4SourceBlock98Keys :
    case4RangeCheck case4ActualBlockKeysOK 98 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock98.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock98 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock98KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock98KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock98KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock98KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
