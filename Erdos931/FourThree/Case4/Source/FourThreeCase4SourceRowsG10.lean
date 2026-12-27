module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock16Enum :
    case4RangeCheck case4RowBlockCheck 16 1 = true :=
  case4BoundedRows_check 16 (by decide +kernel)

private theorem case4SourceBlock16RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry64.2))) && (((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry68.2)))) = true := by decide +kernel

theorem case4SourceBlock16RowsPart0Item0 : case4RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock16KeysPart0Item0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock16RowsPart0Item1 : case4RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock16KeysPart0Item1 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock16RowsPart0Item2 : case4RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock16KeysPart0Item2 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock16RowsPart0Item3 : case4RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock16KeysPart0Item3 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock16RowsPart0 : case4RowsForBlock16Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part0, List.all_cons, List.all_nil, case4SourceBlock16RowsPart0Item0, case4SourceBlock16RowsPart0Item1, case4SourceBlock16RowsPart0Item2, case4SourceBlock16RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart0 :
    case4RowsForBlock16Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart0Item0 (case4BoolAndTrue case4SourceBlock16KeysPart0Item1 (case4BoolAndTrue case4SourceBlock16KeysPart0Item2 (case4BoolAndTrue case4SourceBlock16KeysPart0Item3 rfl))))

theorem case4SourceBlock16RowsPart1Item0 : case4RowOk ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock16KeysPart1Item0 : decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock16RowsPart1Item1 : case4RowOk ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock16KeysPart1Item1 : decide (((16,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock16RowsPart1Item2 : case4RowOk ((16,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock16KeysPart1Item2 : decide (((16,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock16RowsPart1Item3 : case4RowOk ((16,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock16KeysPart1Item3 : decide (((16,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock16RowsPart1 : case4RowsForBlock16Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part1, List.all_cons, List.all_nil, case4SourceBlock16RowsPart1Item0, case4SourceBlock16RowsPart1Item1, case4SourceBlock16RowsPart1Item2, case4SourceBlock16RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart1 :
    case4RowsForBlock16Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart1Item0 (case4BoolAndTrue case4SourceBlock16KeysPart1Item1 (case4BoolAndTrue case4SourceBlock16KeysPart1Item2 (case4BoolAndTrue case4SourceBlock16KeysPart1Item3 rfl))))

private theorem case4SourceBlock16RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry80.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry86.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry70.2))) && (((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry72.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry81.2)))) = true := by decide +kernel

theorem case4SourceBlock16RowsPart2Item0 : case4RowOk ((16,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock16KeysPart2Item0 : decide (((16,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock16RowsPart2Item1 : case4RowOk ((16,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock16KeysPart2Item1 : decide (((16,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock16RowsPart2Item2 : case4RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock16KeysPart2Item2 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock16RowsPart2Item3 : case4RowOk ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock16KeysPart2Item3 : decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock16RowsPart2 : case4RowsForBlock16Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part2, List.all_cons, List.all_nil, case4SourceBlock16RowsPart2Item0, case4SourceBlock16RowsPart2Item1, case4SourceBlock16RowsPart2Item2, case4SourceBlock16RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart2 :
    case4RowsForBlock16Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart2Item0 (case4BoolAndTrue case4SourceBlock16KeysPart2Item1 (case4BoolAndTrue case4SourceBlock16KeysPart2Item2 (case4BoolAndTrue case4SourceBlock16KeysPart2Item3 rfl))))

theorem case4SourceBlock16RowsPart3Item0 : case4RowOk ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock16KeysPart3Item0 : decide (((16,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock16RowsPart3Item1 : case4RowOk ((16,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock16KeysPart3Item1 : decide (((16,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock16RowsPart3Item2 : case4RowOk ((16,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock16KeysPart3Item2 : decide (((16,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock16RowsPart3Item3 : case4RowOk ((16,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock16KeysPart3Item3 : decide (((16,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock16RowsPart3 : case4RowsForBlock16Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part3, List.all_cons, List.all_nil, case4SourceBlock16RowsPart3Item0, case4SourceBlock16RowsPart3Item1, case4SourceBlock16RowsPart3Item2, case4SourceBlock16RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart3 :
    case4RowsForBlock16Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart3Item0 (case4BoolAndTrue case4SourceBlock16KeysPart3Item1 (case4BoolAndTrue case4SourceBlock16KeysPart3Item2 (case4BoolAndTrue case4SourceBlock16KeysPart3Item3 rfl))))

private theorem case4SourceBlock16RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry87.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry74.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry75.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry76.2))) && (((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry82.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry88.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry83.2)))) = true := by decide +kernel

theorem case4SourceBlock16RowsPart4Item0 : case4RowOk ((16,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock16KeysPart4Item0 : decide (((16,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock16RowsPart4Item1 : case4RowOk ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock16KeysPart4Item1 : decide (((16,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock16RowsPart4Item2 : case4RowOk ((16,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock16KeysPart4Item2 : decide (((16,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock16RowsPart4Item3 : case4RowOk ((16,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock16KeysPart4Item3 : decide (((16,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock16RowsPart4 : case4RowsForBlock16Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part4, List.all_cons, List.all_nil, case4SourceBlock16RowsPart4Item0, case4SourceBlock16RowsPart4Item1, case4SourceBlock16RowsPart4Item2, case4SourceBlock16RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart4 :
    case4RowsForBlock16Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart4Item0 (case4BoolAndTrue case4SourceBlock16KeysPart4Item1 (case4BoolAndTrue case4SourceBlock16KeysPart4Item2 (case4BoolAndTrue case4SourceBlock16KeysPart4Item3 rfl))))

theorem case4SourceBlock16RowsPart5Item0 : case4RowOk ((16,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock16KeysPart5Item0 : decide (((16,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock16RowsPart5Item1 : case4RowOk ((16,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock16KeysPart5Item1 : decide (((16,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock16RowsPart5Item2 : case4RowOk ((16,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock16KeysPart5Item2 : decide (((16,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock16RowsPart5Item3 : case4RowOk ((16,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock16KeysPart5Item3 : decide (((16,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock16RowsPart5 : case4RowsForBlock16Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part5, List.all_cons, List.all_nil, case4SourceBlock16RowsPart5Item0, case4SourceBlock16RowsPart5Item1, case4SourceBlock16RowsPart5Item2, case4SourceBlock16RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart5 :
    case4RowsForBlock16Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart5Item0 (case4BoolAndTrue case4SourceBlock16KeysPart5Item1 (case4BoolAndTrue case4SourceBlock16KeysPart5Item2 (case4BoolAndTrue case4SourceBlock16KeysPart5Item3 rfl))))

private theorem case4SourceBlock16RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry89.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry90.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry92.2))) && (((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry101.2)) && ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry102.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry103.2)))) = true := by decide +kernel

theorem case4SourceBlock16RowsPart6Item0 : case4RowOk ((16,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock16KeysPart6Item0 : decide (((16,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock16RowsPart6Item1 : case4RowOk ((16,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock16KeysPart6Item1 : decide (((16,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock16RowsPart6Item2 : case4RowOk ((16,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock16KeysPart6Item2 : decide (((16,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock16RowsPart6Item3 : case4RowOk ((16,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock16KeysPart6Item3 : decide (((16,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock16RowsPart6 : case4RowsForBlock16Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part6, List.all_cons, List.all_nil, case4SourceBlock16RowsPart6Item0, case4SourceBlock16RowsPart6Item1, case4SourceBlock16RowsPart6Item2, case4SourceBlock16RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart6 :
    case4RowsForBlock16Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart6Item0 (case4BoolAndTrue case4SourceBlock16KeysPart6Item1 (case4BoolAndTrue case4SourceBlock16KeysPart6Item2 (case4BoolAndTrue case4SourceBlock16KeysPart6Item3 rfl))))

theorem case4SourceBlock16RowsPart7Item0 : case4RowOk ((16,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock16KeysPart7Item0 : decide (((16,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock16RowsPart7Item1 : case4RowOk ((16,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock16KeysPart7Item1 : decide (((16,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock16RowsPart7Item2 : case4RowOk ((16,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock16KeysPart7Item2 : decide (((16,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock16RowsPart7Item3 : case4RowOk ((16,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock16RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock16KeysPart7Item3 : decide (((16,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock16RowsPart7 : case4RowsForBlock16Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part7, List.all_cons, List.all_nil, case4SourceBlock16RowsPart7Item0, case4SourceBlock16RowsPart7Item1, case4SourceBlock16RowsPart7Item2, case4SourceBlock16RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock16KeysPart7 :
    case4RowsForBlock16Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart7Item0 (case4BoolAndTrue case4SourceBlock16KeysPart7Item1 (case4BoolAndTrue case4SourceBlock16KeysPart7Item2 (case4BoolAndTrue case4SourceBlock16KeysPart7Item3 rfl))))

private theorem case4SourceBlock16RowsPart8Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry78.2) && (sparseRow (case4LookupBlock case4BlockCache 16) case4BEntry79.2)) = true := by decide +kernel

theorem case4SourceBlock16RowsPart8Item0 : case4RowOk ((16,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock16RowsPart8Item0_batch).1)
theorem case4SourceBlock16KeysPart8Item0 : decide (((16,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock16RowsPart8Item1 : case4RowOk ((16,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((16,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock16RowsPart8Item0_batch).2)
theorem case4SourceBlock16KeysPart8Item1 : decide (((16,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((16,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock16RowsPart8 : case4RowsForBlock16Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock16Part8, List.all_cons, List.all_nil, case4SourceBlock16RowsPart8Item0, case4SourceBlock16RowsPart8Item1, Bool.true_and]

theorem case4SourceBlock16KeysPart8 :
    case4RowsForBlock16Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((16,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock16KeysPart8Item0 (case4BoolAndTrue case4SourceBlock16KeysPart8Item1 rfl))

theorem case4SourceBlock16Rows :
    case4RangeCheck case4ActualBlockRowsOK 16 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock16.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock16RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock16RowsPart0 p hp

theorem case4SourceBlock16Keys :
    case4RangeCheck case4ActualBlockKeysOK 16 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock16KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock16KeysPart0 p hp


theorem case4SourceBlock17Enum :
    case4RangeCheck case4RowBlockCheck 17 1 = true :=
  case4BoundedRows_check 17 (by decide +kernel)

private theorem case4SourceBlock17RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry80.2)))) = true := by decide +kernel

theorem case4SourceBlock17RowsPart0Item0 : case4RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock17KeysPart0Item0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock17RowsPart0Item1 : case4RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock17KeysPart0Item1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock17RowsPart0Item2 : case4RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock17KeysPart0Item2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock17RowsPart0Item3 : case4RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock17KeysPart0Item3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock17RowsPart0 : case4RowsForBlock17Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part0, List.all_cons, List.all_nil, case4SourceBlock17RowsPart0Item0, case4SourceBlock17RowsPart0Item1, case4SourceBlock17RowsPart0Item2, case4SourceBlock17RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart0 :
    case4RowsForBlock17Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart0Item0 (case4BoolAndTrue case4SourceBlock17KeysPart0Item1 (case4BoolAndTrue case4SourceBlock17KeysPart0Item2 (case4BoolAndTrue case4SourceBlock17KeysPart0Item3 rfl))))

theorem case4SourceBlock17RowsPart1Item0 : case4RowOk ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock17KeysPart1Item0 : decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock17RowsPart1Item1 : case4RowOk ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock17KeysPart1Item1 : decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock17RowsPart1Item2 : case4RowOk ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock17KeysPart1Item2 : decide (((17,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock17RowsPart1Item3 : case4RowOk ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock17KeysPart1Item3 : decide (((17,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock17RowsPart1 : case4RowsForBlock17Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part1, List.all_cons, List.all_nil, case4SourceBlock17RowsPart1Item0, case4SourceBlock17RowsPart1Item1, case4SourceBlock17RowsPart1Item2, case4SourceBlock17RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart1 :
    case4RowsForBlock17Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart1Item0 (case4BoolAndTrue case4SourceBlock17KeysPart1Item1 (case4BoolAndTrue case4SourceBlock17KeysPart1Item2 (case4BoolAndTrue case4SourceBlock17KeysPart1Item3 rfl))))

private theorem case4SourceBlock17RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry86.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry95.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry70.2))) && (((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry72.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry81.2)))) = true := by decide +kernel

theorem case4SourceBlock17RowsPart2Item0 : case4RowOk ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock17KeysPart2Item0 : decide (((17,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock17RowsPart2Item1 : case4RowOk ((17,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock17KeysPart2Item1 : decide (((17,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95 (by decide))

theorem case4SourceBlock17RowsPart2Item2 : case4RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock17KeysPart2Item2 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock17RowsPart2Item3 : case4RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock17KeysPart2Item3 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock17RowsPart2 : case4RowsForBlock17Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part2, List.all_cons, List.all_nil, case4SourceBlock17RowsPart2Item0, case4SourceBlock17RowsPart2Item1, case4SourceBlock17RowsPart2Item2, case4SourceBlock17RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart2 :
    case4RowsForBlock17Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart2Item0 (case4BoolAndTrue case4SourceBlock17KeysPart2Item1 (case4BoolAndTrue case4SourceBlock17KeysPart2Item2 (case4BoolAndTrue case4SourceBlock17KeysPart2Item3 rfl))))

theorem case4SourceBlock17RowsPart3Item0 : case4RowOk ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock17KeysPart3Item0 : decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock17RowsPart3Item1 : case4RowOk ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock17KeysPart3Item1 : decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock17RowsPart3Item2 : case4RowOk ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock17KeysPart3Item2 : decide (((17,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock17RowsPart3Item3 : case4RowOk ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock17KeysPart3Item3 : decide (((17,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock17RowsPart3 : case4RowsForBlock17Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part3, List.all_cons, List.all_nil, case4SourceBlock17RowsPart3Item0, case4SourceBlock17RowsPart3Item1, case4SourceBlock17RowsPart3Item2, case4SourceBlock17RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart3 :
    case4RowsForBlock17Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart3Item0 (case4BoolAndTrue case4SourceBlock17KeysPart3Item1 (case4BoolAndTrue case4SourceBlock17KeysPart3Item2 (case4BoolAndTrue case4SourceBlock17KeysPart3Item3 rfl))))

private theorem case4SourceBlock17RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry87.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry96.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry75.2))) && (((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry82.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry88.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry97.2)))) = true := by decide +kernel

theorem case4SourceBlock17RowsPart4Item0 : case4RowOk ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock17KeysPart4Item0 : decide (((17,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock17RowsPart4Item1 : case4RowOk ((17,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock17KeysPart4Item1 : decide (((17,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96 (by decide))

theorem case4SourceBlock17RowsPart4Item2 : case4RowOk ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock17KeysPart4Item2 : decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock17RowsPart4Item3 : case4RowOk ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock17KeysPart4Item3 : decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock17RowsPart4 : case4RowsForBlock17Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part4, List.all_cons, List.all_nil, case4SourceBlock17RowsPart4Item0, case4SourceBlock17RowsPart4Item1, case4SourceBlock17RowsPart4Item2, case4SourceBlock17RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart4 :
    case4RowsForBlock17Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart4Item0 (case4BoolAndTrue case4SourceBlock17KeysPart4Item1 (case4BoolAndTrue case4SourceBlock17KeysPart4Item2 (case4BoolAndTrue case4SourceBlock17KeysPart4Item3 rfl))))

theorem case4SourceBlock17RowsPart5Item0 : case4RowOk ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock17KeysPart5Item0 : decide (((17,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock17RowsPart5Item1 : case4RowOk ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock17KeysPart5Item1 : decide (((17,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock17RowsPart5Item2 : case4RowOk ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock17KeysPart5Item2 : decide (((17,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock17RowsPart5Item3 : case4RowOk ((17,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock17KeysPart5Item3 : decide (((17,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97 (by decide))

theorem case4SourceBlock17RowsPart5 : case4RowsForBlock17Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part5, List.all_cons, List.all_nil, case4SourceBlock17RowsPart5Item0, case4SourceBlock17RowsPart5Item1, case4SourceBlock17RowsPart5Item2, case4SourceBlock17RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart5 :
    case4RowsForBlock17Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart5Item0 (case4BoolAndTrue case4SourceBlock17KeysPart5Item1 (case4BoolAndTrue case4SourceBlock17KeysPart5Item2 (case4BoolAndTrue case4SourceBlock17KeysPart5Item3 rfl))))

private theorem case4SourceBlock17RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry83.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry89.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry98.2))) && (((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry90.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry99.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry92.2)))) = true := by decide +kernel

theorem case4SourceBlock17RowsPart6Item0 : case4RowOk ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock17KeysPart6Item0 : decide (((17,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock17RowsPart6Item1 : case4RowOk ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock17KeysPart6Item1 : decide (((17,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock17RowsPart6Item2 : case4RowOk ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock17KeysPart6Item2 : decide (((17,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock17RowsPart6Item3 : case4RowOk ((17,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock17KeysPart6Item3 : decide (((17,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98 (by decide))

theorem case4SourceBlock17RowsPart6 : case4RowsForBlock17Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part6, List.all_cons, List.all_nil, case4SourceBlock17RowsPart6Item0, case4SourceBlock17RowsPart6Item1, case4SourceBlock17RowsPart6Item2, case4SourceBlock17RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart6 :
    case4RowsForBlock17Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart6Item0 (case4BoolAndTrue case4SourceBlock17KeysPart6Item1 (case4BoolAndTrue case4SourceBlock17KeysPart6Item2 (case4BoolAndTrue case4SourceBlock17KeysPart6Item3 rfl))))

theorem case4SourceBlock17RowsPart7Item0 : case4RowOk ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock17KeysPart7Item0 : decide (((17,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock17RowsPart7Item1 : case4RowOk ((17,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock17KeysPart7Item1 : decide (((17,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99 (by decide))

theorem case4SourceBlock17RowsPart7Item2 : case4RowOk ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock17KeysPart7Item2 : decide (((17,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock17RowsPart7Item3 : case4RowOk ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock17KeysPart7Item3 : decide (((17,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock17RowsPart7 : case4RowsForBlock17Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part7, List.all_cons, List.all_nil, case4SourceBlock17RowsPart7Item0, case4SourceBlock17RowsPart7Item1, case4SourceBlock17RowsPart7Item2, case4SourceBlock17RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart7 :
    case4RowsForBlock17Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart7Item0 (case4BoolAndTrue case4SourceBlock17KeysPart7Item1 (case4BoolAndTrue case4SourceBlock17KeysPart7Item2 (case4BoolAndTrue case4SourceBlock17KeysPart7Item3 rfl))))

private theorem case4SourceBlock17RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry101.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry113.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry114.2))) && (((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry102.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry103.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry115.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry116.2)))) = true := by decide +kernel

theorem case4SourceBlock17RowsPart8Item0 : case4RowOk ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock17KeysPart8Item0 : decide (((17,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock17RowsPart8Item1 : case4RowOk ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock17KeysPart8Item1 : decide (((17,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock17RowsPart8Item2 : case4RowOk ((17,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock17KeysPart8Item2 : decide (((17,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113 (by decide))

theorem case4SourceBlock17RowsPart8Item3 : case4RowOk ((17,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock17KeysPart8Item3 : decide (((17,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114 (by decide))

theorem case4SourceBlock17RowsPart8 : case4RowsForBlock17Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part8, List.all_cons, List.all_nil, case4SourceBlock17RowsPart8Item0, case4SourceBlock17RowsPart8Item1, case4SourceBlock17RowsPart8Item2, case4SourceBlock17RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart8 :
    case4RowsForBlock17Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart8Item0 (case4BoolAndTrue case4SourceBlock17KeysPart8Item1 (case4BoolAndTrue case4SourceBlock17KeysPart8Item2 (case4BoolAndTrue case4SourceBlock17KeysPart8Item3 rfl))))

theorem case4SourceBlock17RowsPart9Item0 : case4RowOk ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock17KeysPart9Item0 : decide (((17,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock17RowsPart9Item1 : case4RowOk ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock17KeysPart9Item1 : decide (((17,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock17RowsPart9Item2 : case4RowOk ((17,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock17KeysPart9Item2 : decide (((17,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115 (by decide))

theorem case4SourceBlock17RowsPart9Item3 : case4RowOk ((17,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock17KeysPart9Item3 : decide (((17,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116 (by decide))

theorem case4SourceBlock17RowsPart9 : case4RowsForBlock17Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part9, List.all_cons, List.all_nil, case4SourceBlock17RowsPart9Item0, case4SourceBlock17RowsPart9Item1, case4SourceBlock17RowsPart9Item2, case4SourceBlock17RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart9 :
    case4RowsForBlock17Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart9Item0 (case4BoolAndTrue case4SourceBlock17KeysPart9Item1 (case4BoolAndTrue case4SourceBlock17KeysPart9Item2 (case4BoolAndTrue case4SourceBlock17KeysPart9Item3 rfl))))

private theorem case4SourceBlock17RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry117.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry118.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry119.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry138.2))) && (((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry78.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry79.2)) && ((sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry84.2) && (sparseRow (case4LookupBlock case4BlockCache 17) case4BEntry85.2)))) = true := by decide +kernel

theorem case4SourceBlock17RowsPart10Item0 : case4RowOk ((17,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock17KeysPart10Item0 : decide (((17,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117 (by decide))

theorem case4SourceBlock17RowsPart10Item1 : case4RowOk ((17,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock17KeysPart10Item1 : decide (((17,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118 (by decide))

theorem case4SourceBlock17RowsPart10Item2 : case4RowOk ((17,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock17KeysPart10Item2 : decide (((17,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119 (by decide))

theorem case4SourceBlock17RowsPart10Item3 : case4RowOk ((17,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry138 case4BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock17KeysPart10Item3 : decide (((17,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry138 case4BEntryMem138 (by decide))

theorem case4SourceBlock17RowsPart10 : case4RowsForBlock17Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part10, List.all_cons, List.all_nil, case4SourceBlock17RowsPart10Item0, case4SourceBlock17RowsPart10Item1, case4SourceBlock17RowsPart10Item2, case4SourceBlock17RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart10 :
    case4RowsForBlock17Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart10Item0 (case4BoolAndTrue case4SourceBlock17KeysPart10Item1 (case4BoolAndTrue case4SourceBlock17KeysPart10Item2 (case4BoolAndTrue case4SourceBlock17KeysPart10Item3 rfl))))

theorem case4SourceBlock17RowsPart11Item0 : case4RowOk ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock17KeysPart11Item0 : decide (((17,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock17RowsPart11Item1 : case4RowOk ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock17KeysPart11Item1 : decide (((17,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock17RowsPart11Item2 : case4RowOk ((17,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock17KeysPart11Item2 : decide (((17,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock17RowsPart11Item3 : case4RowOk ((17,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((17,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock17RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock17KeysPart11Item3 : decide (((17,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((17,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock17RowsPart11 : case4RowsForBlock17Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock17Part11, List.all_cons, List.all_nil, case4SourceBlock17RowsPart11Item0, case4SourceBlock17RowsPart11Item1, case4SourceBlock17RowsPart11Item2, case4SourceBlock17RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock17KeysPart11 :
    case4RowsForBlock17Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((17,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock17KeysPart11Item0 (case4BoolAndTrue case4SourceBlock17KeysPart11Item1 (case4BoolAndTrue case4SourceBlock17KeysPart11Item2 (case4BoolAndTrue case4SourceBlock17KeysPart11Item3 rfl))))

theorem case4SourceBlock17Rows :
    case4RangeCheck case4ActualBlockRowsOK 17 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock17.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock17RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock17RowsPart0 p hp

theorem case4SourceBlock17Keys :
    case4RangeCheck case4ActualBlockKeysOK 17 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock17.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock17KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock17KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
