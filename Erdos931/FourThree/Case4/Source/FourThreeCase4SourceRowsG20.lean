module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock77Enum :
    case4RangeCheck case4RowBlockCheck 77 1 = true :=
  case4BoundedRows_check 77 (by decide +kernel)

private theorem case4SourceBlock77RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry210.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry212.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry213.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry214.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry215.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry216.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart0Item0 : case4RowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart0Item0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock77RowsPart0Item1 : case4RowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart0Item1 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock77RowsPart0Item2 : case4RowOk ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart0Item2 : decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock77RowsPart0Item3 : case4RowOk ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart0Item3 : decide (((77,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock77RowsPart0 : case4RowsForBlock77Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part0, List.all_cons, List.all_nil, case4SourceBlock77RowsPart0Item0, case4SourceBlock77RowsPart0Item1, case4SourceBlock77RowsPart0Item2, case4SourceBlock77RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart0 :
    case4RowsForBlock77Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart0Item0 (case4BoolAndTrue case4SourceBlock77KeysPart0Item1 (case4BoolAndTrue case4SourceBlock77KeysPart0Item2 (case4BoolAndTrue case4SourceBlock77KeysPart0Item3 rfl))))

theorem case4SourceBlock77RowsPart1Item0 : case4RowOk ((77,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart1Item0 : decide (((77,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock77RowsPart1Item1 : case4RowOk ((77,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart1Item1 : decide (((77,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock77RowsPart1Item2 : case4RowOk ((77,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart1Item2 : decide (((77,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock77RowsPart1Item3 : case4RowOk ((77,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart1Item3 : decide (((77,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock77RowsPart1 : case4RowsForBlock77Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part1, List.all_cons, List.all_nil, case4SourceBlock77RowsPart1Item0, case4SourceBlock77RowsPart1Item1, case4SourceBlock77RowsPart1Item2, case4SourceBlock77RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart1 :
    case4RowsForBlock77Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart1Item0 (case4BoolAndTrue case4SourceBlock77KeysPart1Item1 (case4BoolAndTrue case4SourceBlock77KeysPart1Item2 (case4BoolAndTrue case4SourceBlock77KeysPart1Item3 rfl))))

private theorem case4SourceBlock77RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry228.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry234.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry243.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry255.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry272.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry219.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart2Item0 : case4RowOk ((77,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart2Item0 : decide (((77,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock77RowsPart2Item1 : case4RowOk ((77,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart2Item1 : decide (((77,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry234 case4BEntryMem234 (by decide))

theorem case4SourceBlock77RowsPart2Item2 : case4RowOk ((77,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry243 case4BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart2Item2 : decide (((77,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry243 case4BEntryMem243 (by decide))

theorem case4SourceBlock77RowsPart2Item3 : case4RowOk ((77,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry255 case4BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart2Item3 : decide (((77,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry255 case4BEntryMem255 (by decide))

theorem case4SourceBlock77RowsPart2 : case4RowsForBlock77Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part2, List.all_cons, List.all_nil, case4SourceBlock77RowsPart2Item0, case4SourceBlock77RowsPart2Item1, case4SourceBlock77RowsPart2Item2, case4SourceBlock77RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart2 :
    case4RowsForBlock77Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart2Item0 (case4BoolAndTrue case4SourceBlock77KeysPart2Item1 (case4BoolAndTrue case4SourceBlock77KeysPart2Item2 (case4BoolAndTrue case4SourceBlock77KeysPart2Item3 rfl))))

theorem case4SourceBlock77RowsPart3Item0 : case4RowOk ((77,⟨3,1,1,1,11,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,11,0⟩) : ℕ × Case4RowKey) case4BEntry272 case4BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart3Item0 : decide (((77,⟨3,1,1,1,11,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,11,0⟩) : ℕ × Case4RowKey) case4BEntry272 case4BEntryMem272 (by decide))

theorem case4SourceBlock77RowsPart3Item1 : case4RowOk ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart3Item1 : decide (((77,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock77RowsPart3Item2 : case4RowOk ((77,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart3Item2 : decide (((77,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock77RowsPart3Item3 : case4RowOk ((77,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart3Item3 : decide (((77,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock77RowsPart3 : case4RowsForBlock77Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part3, List.all_cons, List.all_nil, case4SourceBlock77RowsPart3Item0, case4SourceBlock77RowsPart3Item1, case4SourceBlock77RowsPart3Item2, case4SourceBlock77RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart3 :
    case4RowsForBlock77Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,11,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart3Item0 (case4BoolAndTrue case4SourceBlock77KeysPart3Item1 (case4BoolAndTrue case4SourceBlock77KeysPart3Item2 (case4BoolAndTrue case4SourceBlock77KeysPart3Item3 rfl))))

private theorem case4SourceBlock77RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry221.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry229.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry235.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry244.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry256.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry273.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry222.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart4Item0 : case4RowOk ((77,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart4Item0 : decide (((77,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock77RowsPart4Item1 : case4RowOk ((77,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart4Item1 : decide (((77,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock77RowsPart4Item2 : case4RowOk ((77,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart4Item2 : decide (((77,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock77RowsPart4Item3 : case4RowOk ((77,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart4Item3 : decide (((77,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry235 case4BEntryMem235 (by decide))

theorem case4SourceBlock77RowsPart4 : case4RowsForBlock77Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part4, List.all_cons, List.all_nil, case4SourceBlock77RowsPart4Item0, case4SourceBlock77RowsPart4Item1, case4SourceBlock77RowsPart4Item2, case4SourceBlock77RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart4 :
    case4RowsForBlock77Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart4Item0 (case4BoolAndTrue case4SourceBlock77KeysPart4Item1 (case4BoolAndTrue case4SourceBlock77KeysPart4Item2 (case4BoolAndTrue case4SourceBlock77KeysPart4Item3 rfl))))

theorem case4SourceBlock77RowsPart5Item0 : case4RowOk ((77,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry244 case4BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart5Item0 : decide (((77,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry244 case4BEntryMem244 (by decide))

theorem case4SourceBlock77RowsPart5Item1 : case4RowOk ((77,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry256 case4BEntryMem256
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart5Item1 : decide (((77,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry256 case4BEntryMem256 (by decide))

theorem case4SourceBlock77RowsPart5Item2 : case4RowOk ((77,⟨3,1,1,1,9,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,9,1⟩) : ℕ × Case4RowKey) case4BEntry273 case4BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart5Item2 : decide (((77,⟨3,1,1,1,9,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,9,1⟩) : ℕ × Case4RowKey) case4BEntry273 case4BEntryMem273 (by decide))

theorem case4SourceBlock77RowsPart5Item3 : case4RowOk ((77,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart5Item3 : decide (((77,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock77RowsPart5 : case4RowsForBlock77Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part5, List.all_cons, List.all_nil, case4SourceBlock77RowsPart5Item0, case4SourceBlock77RowsPart5Item1, case4SourceBlock77RowsPart5Item2, case4SourceBlock77RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart5 :
    case4RowsForBlock77Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,9,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart5Item0 (case4BoolAndTrue case4SourceBlock77KeysPart5Item1 (case4BoolAndTrue case4SourceBlock77KeysPart5Item2 (case4BoolAndTrue case4SourceBlock77KeysPart5Item3 rfl))))

private theorem case4SourceBlock77RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry223.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry224.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry230.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry236.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry245.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry257.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry274.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry225.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart6Item0 : case4RowOk ((77,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart6Item0 : decide (((77,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock77RowsPart6Item1 : case4RowOk ((77,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart6Item1 : decide (((77,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock77RowsPart6Item2 : case4RowOk ((77,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart6Item2 : decide (((77,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock77RowsPart6Item3 : case4RowOk ((77,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart6Item3 : decide (((77,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry236 case4BEntryMem236 (by decide))

theorem case4SourceBlock77RowsPart6 : case4RowsForBlock77Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part6, List.all_cons, List.all_nil, case4SourceBlock77RowsPart6Item0, case4SourceBlock77RowsPart6Item1, case4SourceBlock77RowsPart6Item2, case4SourceBlock77RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart6 :
    case4RowsForBlock77Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart6Item0 (case4BoolAndTrue case4SourceBlock77KeysPart6Item1 (case4BoolAndTrue case4SourceBlock77KeysPart6Item2 (case4BoolAndTrue case4SourceBlock77KeysPart6Item3 rfl))))

theorem case4SourceBlock77RowsPart7Item0 : case4RowOk ((77,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry245 case4BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart7Item0 : decide (((77,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry245 case4BEntryMem245 (by decide))

theorem case4SourceBlock77RowsPart7Item1 : case4RowOk ((77,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry257 case4BEntryMem257
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart7Item1 : decide (((77,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry257 case4BEntryMem257 (by decide))

theorem case4SourceBlock77RowsPart7Item2 : case4RowOk ((77,⟨3,1,1,1,7,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,7,2⟩) : ℕ × Case4RowKey) case4BEntry274 case4BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart7Item2 : decide (((77,⟨3,1,1,1,7,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,7,2⟩) : ℕ × Case4RowKey) case4BEntry274 case4BEntryMem274 (by decide))

theorem case4SourceBlock77RowsPart7Item3 : case4RowOk ((77,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart7Item3 : decide (((77,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock77RowsPart7 : case4RowsForBlock77Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part7, List.all_cons, List.all_nil, case4SourceBlock77RowsPart7Item0, case4SourceBlock77RowsPart7Item1, case4SourceBlock77RowsPart7Item2, case4SourceBlock77RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart7 :
    case4RowsForBlock77Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,7,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart7Item0 (case4BoolAndTrue case4SourceBlock77KeysPart7Item1 (case4BoolAndTrue case4SourceBlock77KeysPart7Item2 (case4BoolAndTrue case4SourceBlock77KeysPart7Item3 rfl))))

private theorem case4SourceBlock77RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry231.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry237.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry246.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry258.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry275.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry238.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry247.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry259.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart8Item0 : case4RowOk ((77,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart8Item0 : decide (((77,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock77RowsPart8Item1 : case4RowOk ((77,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart8Item1 : decide (((77,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry237 case4BEntryMem237 (by decide))

theorem case4SourceBlock77RowsPart8Item2 : case4RowOk ((77,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry246 case4BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart8Item2 : decide (((77,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry246 case4BEntryMem246 (by decide))

theorem case4SourceBlock77RowsPart8Item3 : case4RowOk ((77,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry258 case4BEntryMem258
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart8Item3 : decide (((77,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry258 case4BEntryMem258 (by decide))

theorem case4SourceBlock77RowsPart8 : case4RowsForBlock77Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part8, List.all_cons, List.all_nil, case4SourceBlock77RowsPart8Item0, case4SourceBlock77RowsPart8Item1, case4SourceBlock77RowsPart8Item2, case4SourceBlock77RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart8 :
    case4RowsForBlock77Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart8Item0 (case4BoolAndTrue case4SourceBlock77KeysPart8Item1 (case4BoolAndTrue case4SourceBlock77KeysPart8Item2 (case4BoolAndTrue case4SourceBlock77KeysPart8Item3 rfl))))

theorem case4SourceBlock77RowsPart9Item0 : case4RowOk ((77,⟨3,1,1,1,5,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,5,3⟩) : ℕ × Case4RowKey) case4BEntry275 case4BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart9Item0 : decide (((77,⟨3,1,1,1,5,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,5,3⟩) : ℕ × Case4RowKey) case4BEntry275 case4BEntryMem275 (by decide))

theorem case4SourceBlock77RowsPart9Item1 : case4RowOk ((77,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart9Item1 : decide (((77,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry238 case4BEntryMem238 (by decide))

theorem case4SourceBlock77RowsPart9Item2 : case4RowOk ((77,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry247 case4BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart9Item2 : decide (((77,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry247 case4BEntryMem247 (by decide))

theorem case4SourceBlock77RowsPart9Item3 : case4RowOk ((77,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry259 case4BEntryMem259
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart9Item3 : decide (((77,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry259 case4BEntryMem259 (by decide))

theorem case4SourceBlock77RowsPart9 : case4RowsForBlock77Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part9, List.all_cons, List.all_nil, case4SourceBlock77RowsPart9Item0, case4SourceBlock77RowsPart9Item1, case4SourceBlock77RowsPart9Item2, case4SourceBlock77RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart9 :
    case4RowsForBlock77Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,5,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart9Item0 (case4BoolAndTrue case4SourceBlock77KeysPart9Item1 (case4BoolAndTrue case4SourceBlock77KeysPart9Item2 (case4BoolAndTrue case4SourceBlock77KeysPart9Item3 rfl))))

private theorem case4SourceBlock77RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry276.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry260.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry277.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry239.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry240.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry248.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry249.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry261.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart10Item0 : case4RowOk ((77,⟨3,1,1,1,3,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,3,4⟩) : ℕ × Case4RowKey) case4BEntry276 case4BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart10Item0 : decide (((77,⟨3,1,1,1,3,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,3,4⟩) : ℕ × Case4RowKey) case4BEntry276 case4BEntryMem276 (by decide))

theorem case4SourceBlock77RowsPart10Item1 : case4RowOk ((77,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry260 case4BEntryMem260
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart10Item1 : decide (((77,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry260 case4BEntryMem260 (by decide))

theorem case4SourceBlock77RowsPart10Item2 : case4RowOk ((77,⟨3,1,1,1,1,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,1,1,5⟩) : ℕ × Case4RowKey) case4BEntry277 case4BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart10Item2 : decide (((77,⟨3,1,1,1,1,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,1,1,5⟩) : ℕ × Case4RowKey) case4BEntry277 case4BEntryMem277 (by decide))

theorem case4SourceBlock77RowsPart10Item3 : case4RowOk ((77,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart10Item3 : decide (((77,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock77RowsPart10 : case4RowsForBlock77Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part10, List.all_cons, List.all_nil, case4SourceBlock77RowsPart10Item0, case4SourceBlock77RowsPart10Item1, case4SourceBlock77RowsPart10Item2, case4SourceBlock77RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart10 :
    case4RowsForBlock77Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,3,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,1,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart10Item0 (case4BoolAndTrue case4SourceBlock77KeysPart10Item1 (case4BoolAndTrue case4SourceBlock77KeysPart10Item2 (case4BoolAndTrue case4SourceBlock77KeysPart10Item3 rfl))))

theorem case4SourceBlock77RowsPart11Item0 : case4RowOk ((77,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart11Item0 : decide (((77,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock77RowsPart11Item1 : case4RowOk ((77,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart11Item1 : decide (((77,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock77RowsPart11Item2 : case4RowOk ((77,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart11Item2 : decide (((77,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249 (by decide))

theorem case4SourceBlock77RowsPart11Item3 : case4RowOk ((77,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart11Item3 : decide (((77,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry261 case4BEntryMem261 (by decide))

theorem case4SourceBlock77RowsPart11 : case4RowsForBlock77Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part11, List.all_cons, List.all_nil, case4SourceBlock77RowsPart11Item0, case4SourceBlock77RowsPart11Item1, case4SourceBlock77RowsPart11Item2, case4SourceBlock77RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart11 :
    case4RowsForBlock77Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart11Item0 (case4BoolAndTrue case4SourceBlock77KeysPart11Item1 (case4BoolAndTrue case4SourceBlock77KeysPart11Item2 (case4BoolAndTrue case4SourceBlock77KeysPart11Item3 rfl))))

private theorem case4SourceBlock77RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry262.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry278.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry279.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry250.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry251.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry263.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry264.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry280.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart12Item0 : case4RowOk ((77,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry262 case4BEntryMem262
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart12Item0 : decide (((77,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry262 case4BEntryMem262 (by decide))

theorem case4SourceBlock77RowsPart12Item1 : case4RowOk ((77,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry278 case4BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart12Item1 : decide (((77,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry278 case4BEntryMem278 (by decide))

theorem case4SourceBlock77RowsPart12Item2 : case4RowOk ((77,⟨3,1,1,2,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,7,0⟩) : ℕ × Case4RowKey) case4BEntry279 case4BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart12Item2 : decide (((77,⟨3,1,1,2,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,7,0⟩) : ℕ × Case4RowKey) case4BEntry279 case4BEntryMem279 (by decide))

theorem case4SourceBlock77RowsPart12Item3 : case4RowOk ((77,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart12Item3 : decide (((77,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock77RowsPart12 : case4RowsForBlock77Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part12, List.all_cons, List.all_nil, case4SourceBlock77RowsPart12Item0, case4SourceBlock77RowsPart12Item1, case4SourceBlock77RowsPart12Item2, case4SourceBlock77RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart12 :
    case4RowsForBlock77Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart12Item0 (case4BoolAndTrue case4SourceBlock77KeysPart12Item1 (case4BoolAndTrue case4SourceBlock77KeysPart12Item2 (case4BoolAndTrue case4SourceBlock77KeysPart12Item3 rfl))))

theorem case4SourceBlock77RowsPart13Item0 : case4RowOk ((77,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart13Item0 : decide (((77,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251 (by decide))

theorem case4SourceBlock77RowsPart13Item1 : case4RowOk ((77,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart13Item1 : decide (((77,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry263 case4BEntryMem263 (by decide))

theorem case4SourceBlock77RowsPart13Item2 : case4RowOk ((77,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry264 case4BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart13Item2 : decide (((77,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry264 case4BEntryMem264 (by decide))

theorem case4SourceBlock77RowsPart13Item3 : case4RowOk ((77,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry280 case4BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart13Item3 : decide (((77,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry280 case4BEntryMem280 (by decide))

theorem case4SourceBlock77RowsPart13 : case4RowsForBlock77Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part13, List.all_cons, List.all_nil, case4SourceBlock77RowsPart13Item0, case4SourceBlock77RowsPart13Item1, case4SourceBlock77RowsPart13Item2, case4SourceBlock77RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart13 :
    case4RowsForBlock77Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart13Item0 (case4BoolAndTrue case4SourceBlock77KeysPart13Item1 (case4BoolAndTrue case4SourceBlock77KeysPart13Item2 (case4BoolAndTrue case4SourceBlock77KeysPart13Item3 rfl))))

private theorem case4SourceBlock77RowsPart14Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry281.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry265.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry266.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry282.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry283.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry284.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry285.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry267.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart14Item0 : case4RowOk ((77,⟨3,1,1,2,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,5,1⟩) : ℕ × Case4RowKey) case4BEntry281 case4BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart14Item0 : decide (((77,⟨3,1,1,2,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,5,1⟩) : ℕ × Case4RowKey) case4BEntry281 case4BEntryMem281 (by decide))

theorem case4SourceBlock77RowsPart14Item1 : case4RowOk ((77,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart14Item1 : decide (((77,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry265 case4BEntryMem265 (by decide))

theorem case4SourceBlock77RowsPart14Item2 : case4RowOk ((77,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry266 case4BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart14Item2 : decide (((77,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry266 case4BEntryMem266 (by decide))

theorem case4SourceBlock77RowsPart14Item3 : case4RowOk ((77,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry282 case4BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart14Item3 : decide (((77,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry282 case4BEntryMem282 (by decide))

theorem case4SourceBlock77RowsPart14 : case4RowsForBlock77Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part14, List.all_cons, List.all_nil, case4SourceBlock77RowsPart14Item0, case4SourceBlock77RowsPart14Item1, case4SourceBlock77RowsPart14Item2, case4SourceBlock77RowsPart14Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart14 :
    case4RowsForBlock77Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,2,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart14Item0 (case4BoolAndTrue case4SourceBlock77KeysPart14Item1 (case4BoolAndTrue case4SourceBlock77KeysPart14Item2 (case4BoolAndTrue case4SourceBlock77KeysPart14Item3 rfl))))

theorem case4SourceBlock77RowsPart15Item0 : case4RowOk ((77,⟨3,1,1,2,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,3,2⟩) : ℕ × Case4RowKey) case4BEntry283 case4BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart15Item0 : decide (((77,⟨3,1,1,2,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,3,2⟩) : ℕ × Case4RowKey) case4BEntry283 case4BEntryMem283 (by decide))

theorem case4SourceBlock77RowsPart15Item1 : case4RowOk ((77,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry284 case4BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart15Item1 : decide (((77,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry284 case4BEntryMem284 (by decide))

theorem case4SourceBlock77RowsPart15Item2 : case4RowOk ((77,⟨3,1,1,2,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,2,1,3⟩) : ℕ × Case4RowKey) case4BEntry285 case4BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart15Item2 : decide (((77,⟨3,1,1,2,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,2,1,3⟩) : ℕ × Case4RowKey) case4BEntry285 case4BEntryMem285 (by decide))

theorem case4SourceBlock77RowsPart15Item3 : case4RowOk ((77,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry267 case4BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart14Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart15Item3 : decide (((77,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry267 case4BEntryMem267 (by decide))

theorem case4SourceBlock77RowsPart15 : case4RowsForBlock77Part15.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part15, List.all_cons, List.all_nil, case4SourceBlock77RowsPart15Item0, case4SourceBlock77RowsPart15Item1, case4SourceBlock77RowsPart15Item2, case4SourceBlock77RowsPart15Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart15 :
    case4RowsForBlock77Part15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,2,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,2,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart15Item0 (case4BoolAndTrue case4SourceBlock77KeysPart15Item1 (case4BoolAndTrue case4SourceBlock77KeysPart15Item2 (case4BoolAndTrue case4SourceBlock77KeysPart15Item3 rfl))))

private theorem case4SourceBlock77RowsPart16Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry286.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry287.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry288.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry289.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry290.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry226.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry227.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry232.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart16Item0 : case4RowOk ((77,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry286 case4BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart16Item0 : decide (((77,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry286 case4BEntryMem286 (by decide))

theorem case4SourceBlock77RowsPart16Item1 : case4RowOk ((77,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry287 case4BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart16Item1 : decide (((77,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry287 case4BEntryMem287 (by decide))

theorem case4SourceBlock77RowsPart16Item2 : case4RowOk ((77,⟨3,1,1,3,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,3,3,0⟩) : ℕ × Case4RowKey) case4BEntry288 case4BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart16Item2 : decide (((77,⟨3,1,1,3,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,3,3,0⟩) : ℕ × Case4RowKey) case4BEntry288 case4BEntryMem288 (by decide))

theorem case4SourceBlock77RowsPart16Item3 : case4RowOk ((77,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry289 case4BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart16Item3 : decide (((77,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry289 case4BEntryMem289 (by decide))

theorem case4SourceBlock77RowsPart16 : case4RowsForBlock77Part16.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part16, List.all_cons, List.all_nil, case4SourceBlock77RowsPart16Item0, case4SourceBlock77RowsPart16Item1, case4SourceBlock77RowsPart16Item2, case4SourceBlock77RowsPart16Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart16 :
    case4RowsForBlock77Part16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,3,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart16Item0 (case4BoolAndTrue case4SourceBlock77KeysPart16Item1 (case4BoolAndTrue case4SourceBlock77KeysPart16Item2 (case4BoolAndTrue case4SourceBlock77KeysPart16Item3 rfl))))

theorem case4SourceBlock77RowsPart17Item0 : case4RowOk ((77,⟨3,1,1,3,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,1,3,1,1⟩) : ℕ × Case4RowKey) case4BEntry290 case4BEntryMem290
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart17Item0 : decide (((77,⟨3,1,1,3,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,1,3,1,1⟩) : ℕ × Case4RowKey) case4BEntry290 case4BEntryMem290 (by decide))

theorem case4SourceBlock77RowsPart17Item1 : case4RowOk ((77,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart17Item1 : decide (((77,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock77RowsPart17Item2 : case4RowOk ((77,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart17Item2 : decide (((77,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock77RowsPart17Item3 : case4RowOk ((77,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart16Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart17Item3 : decide (((77,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry232 case4BEntryMem232 (by decide))

theorem case4SourceBlock77RowsPart17 : case4RowsForBlock77Part17.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part17, List.all_cons, List.all_nil, case4SourceBlock77RowsPart17Item0, case4SourceBlock77RowsPart17Item1, case4SourceBlock77RowsPart17Item2, case4SourceBlock77RowsPart17Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart17 :
    case4RowsForBlock77Part17.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,3,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart17Item0 (case4BoolAndTrue case4SourceBlock77KeysPart17Item1 (case4BoolAndTrue case4SourceBlock77KeysPart17Item2 (case4BoolAndTrue case4SourceBlock77KeysPart17Item3 rfl))))

private theorem case4SourceBlock77RowsPart18Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry241.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry252.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry268.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry291.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry233.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry242.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry253.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry269.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart18Item0 : case4RowOk ((77,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).1).1).1)
theorem case4SourceBlock77KeysPart18Item0 : decide (((77,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry241 case4BEntryMem241 (by decide))

theorem case4SourceBlock77RowsPart18Item1 : case4RowOk ((77,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry252 case4BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).1).1).2)
theorem case4SourceBlock77KeysPart18Item1 : decide (((77,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry252 case4BEntryMem252 (by decide))

theorem case4SourceBlock77RowsPart18Item2 : case4RowOk ((77,⟨3,1,2,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry268 case4BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart18Item2 : decide (((77,⟨3,1,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry268 case4BEntryMem268 (by decide))

theorem case4SourceBlock77RowsPart18Item3 : case4RowOk ((77,⟨3,1,2,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry291 case4BEntryMem291
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart18Item3 : decide (((77,⟨3,1,2,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry291 case4BEntryMem291 (by decide))

theorem case4SourceBlock77RowsPart18 : case4RowsForBlock77Part18.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part18, List.all_cons, List.all_nil, case4SourceBlock77RowsPart18Item0, case4SourceBlock77RowsPart18Item1, case4SourceBlock77RowsPart18Item2, case4SourceBlock77RowsPart18Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart18 :
    case4RowsForBlock77Part18.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart18Item0 (case4BoolAndTrue case4SourceBlock77KeysPart18Item1 (case4BoolAndTrue case4SourceBlock77KeysPart18Item2 (case4BoolAndTrue case4SourceBlock77KeysPart18Item3 rfl))))

theorem case4SourceBlock77RowsPart19Item0 : case4RowOk ((77,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart19Item0 : decide (((77,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry233 case4BEntryMem233 (by decide))

theorem case4SourceBlock77RowsPart19Item1 : case4RowOk ((77,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart19Item1 : decide (((77,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry242 case4BEntryMem242 (by decide))

theorem case4SourceBlock77RowsPart19Item2 : case4RowOk ((77,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry253 case4BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart19Item2 : decide (((77,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry253 case4BEntryMem253 (by decide))

theorem case4SourceBlock77RowsPart19Item3 : case4RowOk ((77,⟨3,1,2,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry269 case4BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart18Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart19Item3 : decide (((77,⟨3,1,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry269 case4BEntryMem269 (by decide))

theorem case4SourceBlock77RowsPart19 : case4RowsForBlock77Part19.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part19, List.all_cons, List.all_nil, case4SourceBlock77RowsPart19Item0, case4SourceBlock77RowsPart19Item1, case4SourceBlock77RowsPart19Item2, case4SourceBlock77RowsPart19Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart19 :
    case4RowsForBlock77Part19.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart19Item0 (case4BoolAndTrue case4SourceBlock77KeysPart19Item1 (case4BoolAndTrue case4SourceBlock77KeysPart19Item2 (case4BoolAndTrue case4SourceBlock77KeysPart19Item3 rfl))))

private theorem case4SourceBlock77RowsPart20Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry292.2) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry254.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry270.2))) && (((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry293.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry294.2)) && ((sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry271.2) && (sparseRow (case4LookupBlock case4BlockCache 77) case4BEntry295.2)))) = true := by decide +kernel

theorem case4SourceBlock77RowsPart20Item0 : case4RowOk ((77,⟨3,1,2,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry292 case4BEntryMem292
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart20Item0_batch).1).1)
theorem case4SourceBlock77KeysPart20Item0 : decide (((77,⟨3,1,2,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry292 case4BEntryMem292 (by decide))

theorem case4SourceBlock77RowsPart20Item1 : case4RowOk ((77,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry254 case4BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart20Item0_batch).1).2).1)
theorem case4SourceBlock77KeysPart20Item1 : decide (((77,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry254 case4BEntryMem254 (by decide))

theorem case4SourceBlock77RowsPart20Item2 : case4RowOk ((77,⟨3,1,2,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry270 case4BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart20Item0_batch).1).2).2)
theorem case4SourceBlock77KeysPart20Item2 : decide (((77,⟨3,1,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry270 case4BEntryMem270 (by decide))

theorem case4SourceBlock77RowsPart20Item3 : case4RowOk ((77,⟨3,1,2,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry293 case4BEntryMem293
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart20Item0_batch).2).1).1)
theorem case4SourceBlock77KeysPart20Item3 : decide (((77,⟨3,1,2,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry293 case4BEntryMem293 (by decide))

theorem case4SourceBlock77RowsPart20 : case4RowsForBlock77Part20.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part20, List.all_cons, List.all_nil, case4SourceBlock77RowsPart20Item0, case4SourceBlock77RowsPart20Item1, case4SourceBlock77RowsPart20Item2, case4SourceBlock77RowsPart20Item3, Bool.true_and]

theorem case4SourceBlock77KeysPart20 :
    case4RowsForBlock77Part20.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,2,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart20Item0 (case4BoolAndTrue case4SourceBlock77KeysPart20Item1 (case4BoolAndTrue case4SourceBlock77KeysPart20Item2 (case4BoolAndTrue case4SourceBlock77KeysPart20Item3 rfl))))

theorem case4SourceBlock77RowsPart21Item0 : case4RowOk ((77,⟨3,1,2,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,2,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry294 case4BEntryMem294
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart20Item0_batch).2).1).2)
theorem case4SourceBlock77KeysPart21Item0 : decide (((77,⟨3,1,2,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,2,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry294 case4BEntryMem294 (by decide))

theorem case4SourceBlock77RowsPart21Item1 : case4RowOk ((77,⟨3,1,3,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry271 case4BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart20Item0_batch).2).2).1)
theorem case4SourceBlock77KeysPart21Item1 : decide (((77,⟨3,1,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry271 case4BEntryMem271 (by decide))

theorem case4SourceBlock77RowsPart21Item2 : case4RowOk ((77,⟨3,1,3,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((77,⟨3,1,3,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry295 case4BEntryMem295
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock77RowsPart20Item0_batch).2).2).2)
theorem case4SourceBlock77KeysPart21Item2 : decide (((77,⟨3,1,3,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((77,⟨3,1,3,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry295 case4BEntryMem295 (by decide))

theorem case4SourceBlock77RowsPart21 : case4RowsForBlock77Part21.all case4RowOk = true := by
  simp only [case4RowsForBlock77Part21, List.all_cons, List.all_nil, case4SourceBlock77RowsPart21Item0, case4SourceBlock77RowsPart21Item1, case4SourceBlock77RowsPart21Item2, Bool.true_and]

theorem case4SourceBlock77KeysPart21 :
    case4RowsForBlock77Part21.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,2,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((77,⟨3,1,3,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock77KeysPart21Item0 (case4BoolAndTrue case4SourceBlock77KeysPart21Item1 (case4BoolAndTrue case4SourceBlock77KeysPart21Item2 rfl)))

theorem case4SourceBlock77Rows :
    case4RangeCheck case4ActualBlockRowsOK 77 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock77.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock77 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock77RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock77RowsPart0 p hp

theorem case4SourceBlock77Keys :
    case4RangeCheck case4ActualBlockKeysOK 77 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock77.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock77 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock77KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock77KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
