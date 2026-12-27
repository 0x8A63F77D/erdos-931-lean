module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock5Enum :
    case4RangeCheck case4RowBlockCheck 5 1 = true :=
  case4BoundedRows_check 5 (by decide +kernel)

private theorem case4SourceBlock5RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry64.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry68.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart0Item0 : case4RowOk ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart0Item0 : decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock5RowsPart0Item1 : case4RowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart0Item1 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock5RowsPart0Item2 : case4RowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart0Item2 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock5RowsPart0Item3 : case4RowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart0Item3 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock5RowsPart0 : case4RowsForBlock5Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part0, List.all_cons, List.all_nil, case4SourceBlock5RowsPart0Item0, case4SourceBlock5RowsPart0Item1, case4SourceBlock5RowsPart0Item2, case4SourceBlock5RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart0 :
    case4RowsForBlock5Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart0Item0 (case4BoolAndTrue case4SourceBlock5KeysPart0Item1 (case4BoolAndTrue case4SourceBlock5KeysPart0Item2 (case4BoolAndTrue case4SourceBlock5KeysPart0Item3 rfl))))

theorem case4SourceBlock5RowsPart1Item0 : case4RowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart1Item0 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock5RowsPart1Item1 : case4RowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart1Item1 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock5RowsPart1Item2 : case4RowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart1Item2 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock5RowsPart1Item3 : case4RowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart1Item3 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock5RowsPart1 : case4RowsForBlock5Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part1, List.all_cons, List.all_nil, case4SourceBlock5RowsPart1Item0, case4SourceBlock5RowsPart1Item1, case4SourceBlock5RowsPart1Item2, case4SourceBlock5RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart1 :
    case4RowsForBlock5Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart1Item0 (case4BoolAndTrue case4SourceBlock5KeysPart1Item1 (case4BoolAndTrue case4SourceBlock5KeysPart1Item2 (case4BoolAndTrue case4SourceBlock5KeysPart1Item3 rfl))))

private theorem case4SourceBlock5RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry80.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry86.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry95.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry107.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry124.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry71.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart2Item0 : case4RowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart2Item0 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock5RowsPart2Item1 : case4RowOk ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart2Item1 : decide (((5,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock5RowsPart2Item2 : case4RowOk ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart2Item2 : decide (((5,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95 (by decide))

theorem case4SourceBlock5RowsPart2Item3 : case4RowOk ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry107 case4BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart2Item3 : decide (((5,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry107 case4BEntryMem107 (by decide))

theorem case4SourceBlock5RowsPart2 : case4RowsForBlock5Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part2, List.all_cons, List.all_nil, case4SourceBlock5RowsPart2Item0, case4SourceBlock5RowsPart2Item1, case4SourceBlock5RowsPart2Item2, case4SourceBlock5RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart2 :
    case4RowsForBlock5Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart2Item0 (case4BoolAndTrue case4SourceBlock5KeysPart2Item1 (case4BoolAndTrue case4SourceBlock5KeysPart2Item2 (case4BoolAndTrue case4SourceBlock5KeysPart2Item3 rfl))))

theorem case4SourceBlock5RowsPart3Item0 : case4RowOk ((5,⟨1,1,1,1,11,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,11,0⟩) : ℕ × Case4RowKey) case4BEntry124 case4BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart3Item0 : decide (((5,⟨1,1,1,1,11,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,11,0⟩) : ℕ × Case4RowKey) case4BEntry124 case4BEntryMem124 (by decide))

theorem case4SourceBlock5RowsPart3Item1 : case4RowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart3Item1 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock5RowsPart3Item2 : case4RowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart3Item2 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock5RowsPart3Item3 : case4RowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart3Item3 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock5RowsPart3 : case4RowsForBlock5Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part3, List.all_cons, List.all_nil, case4SourceBlock5RowsPart3Item0, case4SourceBlock5RowsPart3Item1, case4SourceBlock5RowsPart3Item2, case4SourceBlock5RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart3 :
    case4RowsForBlock5Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,11,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart3Item0 (case4BoolAndTrue case4SourceBlock5KeysPart3Item1 (case4BoolAndTrue case4SourceBlock5KeysPart3Item2 (case4BoolAndTrue case4SourceBlock5KeysPart3Item3 rfl))))

private theorem case4SourceBlock5RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry73.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry87.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry96.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry108.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry125.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry74.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart4Item0 : case4RowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart4Item0 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock5RowsPart4Item1 : case4RowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart4Item1 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock5RowsPart4Item2 : case4RowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart4Item2 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock5RowsPart4Item3 : case4RowOk ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart4Item3 : decide (((5,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock5RowsPart4 : case4RowsForBlock5Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part4, List.all_cons, List.all_nil, case4SourceBlock5RowsPart4Item0, case4SourceBlock5RowsPart4Item1, case4SourceBlock5RowsPart4Item2, case4SourceBlock5RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart4 :
    case4RowsForBlock5Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart4Item0 (case4BoolAndTrue case4SourceBlock5KeysPart4Item1 (case4BoolAndTrue case4SourceBlock5KeysPart4Item2 (case4BoolAndTrue case4SourceBlock5KeysPart4Item3 rfl))))

theorem case4SourceBlock5RowsPart5Item0 : case4RowOk ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart5Item0 : decide (((5,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96 (by decide))

theorem case4SourceBlock5RowsPart5Item1 : case4RowOk ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry108 case4BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart5Item1 : decide (((5,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry108 case4BEntryMem108 (by decide))

theorem case4SourceBlock5RowsPart5Item2 : case4RowOk ((5,⟨1,1,1,1,9,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,9,1⟩) : ℕ × Case4RowKey) case4BEntry125 case4BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart5Item2 : decide (((5,⟨1,1,1,1,9,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,9,1⟩) : ℕ × Case4RowKey) case4BEntry125 case4BEntryMem125 (by decide))

theorem case4SourceBlock5RowsPart5Item3 : case4RowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart5Item3 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock5RowsPart5 : case4RowsForBlock5Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part5, List.all_cons, List.all_nil, case4SourceBlock5RowsPart5Item0, case4SourceBlock5RowsPart5Item1, case4SourceBlock5RowsPart5Item2, case4SourceBlock5RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart5 :
    case4RowsForBlock5Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,9,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart5Item0 (case4BoolAndTrue case4SourceBlock5KeysPart5Item1 (case4BoolAndTrue case4SourceBlock5KeysPart5Item2 (case4BoolAndTrue case4SourceBlock5KeysPart5Item3 rfl))))

private theorem case4SourceBlock5RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry75.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry76.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry82.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry88.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry97.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry109.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry126.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry77.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart6Item0 : case4RowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart6Item0 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock5RowsPart6Item1 : case4RowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart6Item1 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock5RowsPart6Item2 : case4RowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart6Item2 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock5RowsPart6Item3 : case4RowOk ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart6Item3 : decide (((5,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock5RowsPart6 : case4RowsForBlock5Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part6, List.all_cons, List.all_nil, case4SourceBlock5RowsPart6Item0, case4SourceBlock5RowsPart6Item1, case4SourceBlock5RowsPart6Item2, case4SourceBlock5RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart6 :
    case4RowsForBlock5Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart6Item0 (case4BoolAndTrue case4SourceBlock5KeysPart6Item1 (case4BoolAndTrue case4SourceBlock5KeysPart6Item2 (case4BoolAndTrue case4SourceBlock5KeysPart6Item3 rfl))))

theorem case4SourceBlock5RowsPart7Item0 : case4RowOk ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart7Item0 : decide (((5,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97 (by decide))

theorem case4SourceBlock5RowsPart7Item1 : case4RowOk ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry109 case4BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart7Item1 : decide (((5,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry109 case4BEntryMem109 (by decide))

theorem case4SourceBlock5RowsPart7Item2 : case4RowOk ((5,⟨1,1,1,1,7,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,7,2⟩) : ℕ × Case4RowKey) case4BEntry126 case4BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart7Item2 : decide (((5,⟨1,1,1,1,7,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,7,2⟩) : ℕ × Case4RowKey) case4BEntry126 case4BEntryMem126 (by decide))

theorem case4SourceBlock5RowsPart7Item3 : case4RowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart7Item3 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock5RowsPart7 : case4RowsForBlock5Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part7, List.all_cons, List.all_nil, case4SourceBlock5RowsPart7Item0, case4SourceBlock5RowsPart7Item1, case4SourceBlock5RowsPart7Item2, case4SourceBlock5RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart7 :
    case4RowsForBlock5Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,7,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart7Item0 (case4BoolAndTrue case4SourceBlock5KeysPart7Item1 (case4BoolAndTrue case4SourceBlock5KeysPart7Item2 (case4BoolAndTrue case4SourceBlock5KeysPart7Item3 rfl))))

private theorem case4SourceBlock5RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry89.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry98.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry110.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry127.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry90.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry99.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry111.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart8Item0 : case4RowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart8Item0 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock5RowsPart8Item1 : case4RowOk ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart8Item1 : decide (((5,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock5RowsPart8Item2 : case4RowOk ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart8Item2 : decide (((5,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98 (by decide))

theorem case4SourceBlock5RowsPart8Item3 : case4RowOk ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry110 case4BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart8Item3 : decide (((5,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry110 case4BEntryMem110 (by decide))

theorem case4SourceBlock5RowsPart8 : case4RowsForBlock5Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part8, List.all_cons, List.all_nil, case4SourceBlock5RowsPart8Item0, case4SourceBlock5RowsPart8Item1, case4SourceBlock5RowsPart8Item2, case4SourceBlock5RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart8 :
    case4RowsForBlock5Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart8Item0 (case4BoolAndTrue case4SourceBlock5KeysPart8Item1 (case4BoolAndTrue case4SourceBlock5KeysPart8Item2 (case4BoolAndTrue case4SourceBlock5KeysPart8Item3 rfl))))

theorem case4SourceBlock5RowsPart9Item0 : case4RowOk ((5,⟨1,1,1,1,5,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,5,3⟩) : ℕ × Case4RowKey) case4BEntry127 case4BEntryMem127
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart9Item0 : decide (((5,⟨1,1,1,1,5,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,5,3⟩) : ℕ × Case4RowKey) case4BEntry127 case4BEntryMem127 (by decide))

theorem case4SourceBlock5RowsPart9Item1 : case4RowOk ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart9Item1 : decide (((5,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock5RowsPart9Item2 : case4RowOk ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart9Item2 : decide (((5,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99 (by decide))

theorem case4SourceBlock5RowsPart9Item3 : case4RowOk ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry111 case4BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart9Item3 : decide (((5,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry111 case4BEntryMem111 (by decide))

theorem case4SourceBlock5RowsPart9 : case4RowsForBlock5Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part9, List.all_cons, List.all_nil, case4SourceBlock5RowsPart9Item0, case4SourceBlock5RowsPart9Item1, case4SourceBlock5RowsPart9Item2, case4SourceBlock5RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart9 :
    case4RowsForBlock5Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,5,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart9Item0 (case4BoolAndTrue case4SourceBlock5KeysPart9Item1 (case4BoolAndTrue case4SourceBlock5KeysPart9Item2 (case4BoolAndTrue case4SourceBlock5KeysPart9Item3 rfl))))

private theorem case4SourceBlock5RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry128.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry112.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry129.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry91.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry92.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry100.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry101.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry113.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart10Item0 : case4RowOk ((5,⟨1,1,1,1,3,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,3,4⟩) : ℕ × Case4RowKey) case4BEntry128 case4BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart10Item0 : decide (((5,⟨1,1,1,1,3,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,3,4⟩) : ℕ × Case4RowKey) case4BEntry128 case4BEntryMem128 (by decide))

theorem case4SourceBlock5RowsPart10Item1 : case4RowOk ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry112 case4BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart10Item1 : decide (((5,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry112 case4BEntryMem112 (by decide))

theorem case4SourceBlock5RowsPart10Item2 : case4RowOk ((5,⟨1,1,1,1,1,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,1,1,5⟩) : ℕ × Case4RowKey) case4BEntry129 case4BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart10Item2 : decide (((5,⟨1,1,1,1,1,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,1,1,5⟩) : ℕ × Case4RowKey) case4BEntry129 case4BEntryMem129 (by decide))

theorem case4SourceBlock5RowsPart10Item3 : case4RowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart10Item3 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock5RowsPart10 : case4RowsForBlock5Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part10, List.all_cons, List.all_nil, case4SourceBlock5RowsPart10Item0, case4SourceBlock5RowsPart10Item1, case4SourceBlock5RowsPart10Item2, case4SourceBlock5RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart10 :
    case4RowsForBlock5Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,3,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart10Item0 (case4BoolAndTrue case4SourceBlock5KeysPart10Item1 (case4BoolAndTrue case4SourceBlock5KeysPart10Item2 (case4BoolAndTrue case4SourceBlock5KeysPart10Item3 rfl))))

theorem case4SourceBlock5RowsPart11Item0 : case4RowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart11Item0 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock5RowsPart11Item1 : case4RowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart11Item1 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock5RowsPart11Item2 : case4RowOk ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart11Item2 : decide (((5,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock5RowsPart11Item3 : case4RowOk ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart11Item3 : decide (((5,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113 (by decide))

theorem case4SourceBlock5RowsPart11 : case4RowsForBlock5Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part11, List.all_cons, List.all_nil, case4SourceBlock5RowsPart11Item0, case4SourceBlock5RowsPart11Item1, case4SourceBlock5RowsPart11Item2, case4SourceBlock5RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart11 :
    case4RowsForBlock5Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart11Item0 (case4BoolAndTrue case4SourceBlock5KeysPart11Item1 (case4BoolAndTrue case4SourceBlock5KeysPart11Item2 (case4BoolAndTrue case4SourceBlock5KeysPart11Item3 rfl))))

private theorem case4SourceBlock5RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry114.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry130.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry131.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry102.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry103.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry115.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry116.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry132.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart12Item0 : case4RowOk ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart12Item0 : decide (((5,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114 (by decide))

theorem case4SourceBlock5RowsPart12Item1 : case4RowOk ((5,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry130 case4BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart12Item1 : decide (((5,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry130 case4BEntryMem130 (by decide))

theorem case4SourceBlock5RowsPart12Item2 : case4RowOk ((5,⟨1,1,1,2,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,7,0⟩) : ℕ × Case4RowKey) case4BEntry131 case4BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart12Item2 : decide (((5,⟨1,1,1,2,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,7,0⟩) : ℕ × Case4RowKey) case4BEntry131 case4BEntryMem131 (by decide))

theorem case4SourceBlock5RowsPart12Item3 : case4RowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart12Item3 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock5RowsPart12 : case4RowsForBlock5Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part12, List.all_cons, List.all_nil, case4SourceBlock5RowsPart12Item0, case4SourceBlock5RowsPart12Item1, case4SourceBlock5RowsPart12Item2, case4SourceBlock5RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart12 :
    case4RowsForBlock5Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart12Item0 (case4BoolAndTrue case4SourceBlock5KeysPart12Item1 (case4BoolAndTrue case4SourceBlock5KeysPart12Item2 (case4BoolAndTrue case4SourceBlock5KeysPart12Item3 rfl))))

theorem case4SourceBlock5RowsPart13Item0 : case4RowOk ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart13Item0 : decide (((5,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock5RowsPart13Item1 : case4RowOk ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart13Item1 : decide (((5,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115 (by decide))

theorem case4SourceBlock5RowsPart13Item2 : case4RowOk ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart13Item2 : decide (((5,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116 (by decide))

theorem case4SourceBlock5RowsPart13Item3 : case4RowOk ((5,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry132 case4BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart13Item3 : decide (((5,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry132 case4BEntryMem132 (by decide))

theorem case4SourceBlock5RowsPart13 : case4RowsForBlock5Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part13, List.all_cons, List.all_nil, case4SourceBlock5RowsPart13Item0, case4SourceBlock5RowsPart13Item1, case4SourceBlock5RowsPart13Item2, case4SourceBlock5RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart13 :
    case4RowsForBlock5Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart13Item0 (case4BoolAndTrue case4SourceBlock5KeysPart13Item1 (case4BoolAndTrue case4SourceBlock5KeysPart13Item2 (case4BoolAndTrue case4SourceBlock5KeysPart13Item3 rfl))))

private theorem case4SourceBlock5RowsPart14Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry133.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry117.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry118.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry134.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry135.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry136.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry137.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry119.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart14Item0 : case4RowOk ((5,⟨1,1,1,2,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,5,1⟩) : ℕ × Case4RowKey) case4BEntry133 case4BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart14Item0 : decide (((5,⟨1,1,1,2,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,5,1⟩) : ℕ × Case4RowKey) case4BEntry133 case4BEntryMem133 (by decide))

theorem case4SourceBlock5RowsPart14Item1 : case4RowOk ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart14Item1 : decide (((5,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117 (by decide))

theorem case4SourceBlock5RowsPart14Item2 : case4RowOk ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart14Item2 : decide (((5,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118 (by decide))

theorem case4SourceBlock5RowsPart14Item3 : case4RowOk ((5,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry134 case4BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart14Item3 : decide (((5,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry134 case4BEntryMem134 (by decide))

theorem case4SourceBlock5RowsPart14 : case4RowsForBlock5Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part14, List.all_cons, List.all_nil, case4SourceBlock5RowsPart14Item0, case4SourceBlock5RowsPart14Item1, case4SourceBlock5RowsPart14Item2, case4SourceBlock5RowsPart14Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart14 :
    case4RowsForBlock5Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart14Item0 (case4BoolAndTrue case4SourceBlock5KeysPart14Item1 (case4BoolAndTrue case4SourceBlock5KeysPart14Item2 (case4BoolAndTrue case4SourceBlock5KeysPart14Item3 rfl))))

theorem case4SourceBlock5RowsPart15Item0 : case4RowOk ((5,⟨1,1,1,2,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,3,2⟩) : ℕ × Case4RowKey) case4BEntry135 case4BEntryMem135
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart15Item0 : decide (((5,⟨1,1,1,2,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,3,2⟩) : ℕ × Case4RowKey) case4BEntry135 case4BEntryMem135 (by decide))

theorem case4SourceBlock5RowsPart15Item1 : case4RowOk ((5,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry136 case4BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart15Item1 : decide (((5,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry136 case4BEntryMem136 (by decide))

theorem case4SourceBlock5RowsPart15Item2 : case4RowOk ((5,⟨1,1,1,2,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,2,1,3⟩) : ℕ × Case4RowKey) case4BEntry137 case4BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart15Item2 : decide (((5,⟨1,1,1,2,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,2,1,3⟩) : ℕ × Case4RowKey) case4BEntry137 case4BEntryMem137 (by decide))

theorem case4SourceBlock5RowsPart15Item3 : case4RowOk ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart14Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart15Item3 : decide (((5,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119 (by decide))

theorem case4SourceBlock5RowsPart15 : case4RowsForBlock5Part15.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part15, List.all_cons, List.all_nil, case4SourceBlock5RowsPart15Item0, case4SourceBlock5RowsPart15Item1, case4SourceBlock5RowsPart15Item2, case4SourceBlock5RowsPart15Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart15 :
    case4RowsForBlock5Part15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,2,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,2,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart15Item0 (case4BoolAndTrue case4SourceBlock5KeysPart15Item1 (case4BoolAndTrue case4SourceBlock5KeysPart15Item2 (case4BoolAndTrue case4SourceBlock5KeysPart15Item3 rfl))))

private theorem case4SourceBlock5RowsPart16Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry138.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry139.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry140.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry141.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry142.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry78.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry79.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry84.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart16Item0 : case4RowOk ((5,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry138 case4BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart16Item0 : decide (((5,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry138 case4BEntryMem138 (by decide))

theorem case4SourceBlock5RowsPart16Item1 : case4RowOk ((5,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry139 case4BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart16Item1 : decide (((5,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry139 case4BEntryMem139 (by decide))

theorem case4SourceBlock5RowsPart16Item2 : case4RowOk ((5,⟨1,1,1,3,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,3,3,0⟩) : ℕ × Case4RowKey) case4BEntry140 case4BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart16Item2 : decide (((5,⟨1,1,1,3,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,3,3,0⟩) : ℕ × Case4RowKey) case4BEntry140 case4BEntryMem140 (by decide))

theorem case4SourceBlock5RowsPart16Item3 : case4RowOk ((5,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry141 case4BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart16Item3 : decide (((5,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry141 case4BEntryMem141 (by decide))

theorem case4SourceBlock5RowsPart16 : case4RowsForBlock5Part16.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part16, List.all_cons, List.all_nil, case4SourceBlock5RowsPart16Item0, case4SourceBlock5RowsPart16Item1, case4SourceBlock5RowsPart16Item2, case4SourceBlock5RowsPart16Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart16 :
    case4RowsForBlock5Part16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart16Item0 (case4BoolAndTrue case4SourceBlock5KeysPart16Item1 (case4BoolAndTrue case4SourceBlock5KeysPart16Item2 (case4BoolAndTrue case4SourceBlock5KeysPart16Item3 rfl))))

theorem case4SourceBlock5RowsPart17Item0 : case4RowOk ((5,⟨1,1,1,3,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,1,3,1,1⟩) : ℕ × Case4RowKey) case4BEntry142 case4BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart17Item0 : decide (((5,⟨1,1,1,3,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,1,3,1,1⟩) : ℕ × Case4RowKey) case4BEntry142 case4BEntryMem142 (by decide))

theorem case4SourceBlock5RowsPart17Item1 : case4RowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart17Item1 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock5RowsPart17Item2 : case4RowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart17Item2 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock5RowsPart17Item3 : case4RowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart16Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart17Item3 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock5RowsPart17 : case4RowsForBlock5Part17.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part17, List.all_cons, List.all_nil, case4SourceBlock5RowsPart17Item0, case4SourceBlock5RowsPart17Item1, case4SourceBlock5RowsPart17Item2, case4SourceBlock5RowsPart17Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart17 :
    case4RowsForBlock5Part17.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,3,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart17Item0 (case4BoolAndTrue case4SourceBlock5KeysPart17Item1 (case4BoolAndTrue case4SourceBlock5KeysPart17Item2 (case4BoolAndTrue case4SourceBlock5KeysPart17Item3 rfl))))

private theorem case4SourceBlock5RowsPart18Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry93.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry104.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry120.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry143.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry85.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry94.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry105.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry121.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart18Item0 : case4RowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).1).1).1)
theorem case4SourceBlock5KeysPart18Item0 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93 (by decide))

theorem case4SourceBlock5RowsPart18Item1 : case4RowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).1).1).2)
theorem case4SourceBlock5KeysPart18Item1 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104 (by decide))

theorem case4SourceBlock5RowsPart18Item2 : case4RowOk ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry120 case4BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart18Item2 : decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry120 case4BEntryMem120 (by decide))

theorem case4SourceBlock5RowsPart18Item3 : case4RowOk ((5,⟨1,1,2,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry143 case4BEntryMem143
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart18Item3 : decide (((5,⟨1,1,2,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry143 case4BEntryMem143 (by decide))

theorem case4SourceBlock5RowsPart18 : case4RowsForBlock5Part18.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part18, List.all_cons, List.all_nil, case4SourceBlock5RowsPart18Item0, case4SourceBlock5RowsPart18Item1, case4SourceBlock5RowsPart18Item2, case4SourceBlock5RowsPart18Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart18 :
    case4RowsForBlock5Part18.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart18Item0 (case4BoolAndTrue case4SourceBlock5KeysPart18Item1 (case4BoolAndTrue case4SourceBlock5KeysPart18Item2 (case4BoolAndTrue case4SourceBlock5KeysPart18Item3 rfl))))

theorem case4SourceBlock5RowsPart19Item0 : case4RowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart19Item0 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock5RowsPart19Item1 : case4RowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart19Item1 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94 (by decide))

theorem case4SourceBlock5RowsPart19Item2 : case4RowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart19Item2 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105 (by decide))

theorem case4SourceBlock5RowsPart19Item3 : case4RowOk ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry121 case4BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart18Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart19Item3 : decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry121 case4BEntryMem121 (by decide))

theorem case4SourceBlock5RowsPart19 : case4RowsForBlock5Part19.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part19, List.all_cons, List.all_nil, case4SourceBlock5RowsPart19Item0, case4SourceBlock5RowsPart19Item1, case4SourceBlock5RowsPart19Item2, case4SourceBlock5RowsPart19Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart19 :
    case4RowsForBlock5Part19.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart19Item0 (case4BoolAndTrue case4SourceBlock5KeysPart19Item1 (case4BoolAndTrue case4SourceBlock5KeysPart19Item2 (case4BoolAndTrue case4SourceBlock5KeysPart19Item3 rfl))))

private theorem case4SourceBlock5RowsPart20Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry144.2) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry106.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry122.2))) && (((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry145.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry146.2)) && ((sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry123.2) && (sparseRow (case4LookupBlock case4BlockCache 5) case4BEntry147.2)))) = true := by decide +kernel

theorem case4SourceBlock5RowsPart20Item0 : case4RowOk ((5,⟨1,1,2,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry144 case4BEntryMem144
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart20Item0_batch).1).1)
theorem case4SourceBlock5KeysPart20Item0 : decide (((5,⟨1,1,2,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry144 case4BEntryMem144 (by decide))

theorem case4SourceBlock5RowsPart20Item1 : case4RowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart20Item0_batch).1).2).1)
theorem case4SourceBlock5KeysPart20Item1 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106 (by decide))

theorem case4SourceBlock5RowsPart20Item2 : case4RowOk ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry122 case4BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart20Item0_batch).1).2).2)
theorem case4SourceBlock5KeysPart20Item2 : decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry122 case4BEntryMem122 (by decide))

theorem case4SourceBlock5RowsPart20Item3 : case4RowOk ((5,⟨1,1,2,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry145 case4BEntryMem145
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart20Item0_batch).2).1).1)
theorem case4SourceBlock5KeysPart20Item3 : decide (((5,⟨1,1,2,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry145 case4BEntryMem145 (by decide))

theorem case4SourceBlock5RowsPart20 : case4RowsForBlock5Part20.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part20, List.all_cons, List.all_nil, case4SourceBlock5RowsPart20Item0, case4SourceBlock5RowsPart20Item1, case4SourceBlock5RowsPart20Item2, case4SourceBlock5RowsPart20Item3, Bool.true_and]

theorem case4SourceBlock5KeysPart20 :
    case4RowsForBlock5Part20.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,2,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,2,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart20Item0 (case4BoolAndTrue case4SourceBlock5KeysPart20Item1 (case4BoolAndTrue case4SourceBlock5KeysPart20Item2 (case4BoolAndTrue case4SourceBlock5KeysPart20Item3 rfl))))

theorem case4SourceBlock5RowsPart21Item0 : case4RowOk ((5,⟨1,1,2,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,2,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry146 case4BEntryMem146
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart20Item0_batch).2).1).2)
theorem case4SourceBlock5KeysPart21Item0 : decide (((5,⟨1,1,2,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,2,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry146 case4BEntryMem146 (by decide))

theorem case4SourceBlock5RowsPart21Item1 : case4RowOk ((5,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry123 case4BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart20Item0_batch).2).2).1)
theorem case4SourceBlock5KeysPart21Item1 : decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry123 case4BEntryMem123 (by decide))

theorem case4SourceBlock5RowsPart21Item2 : case4RowOk ((5,⟨1,1,3,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((5,⟨1,1,3,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry147 case4BEntryMem147
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock5RowsPart20Item0_batch).2).2).2)
theorem case4SourceBlock5KeysPart21Item2 : decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((5,⟨1,1,3,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry147 case4BEntryMem147 (by decide))

theorem case4SourceBlock5RowsPart21 : case4RowsForBlock5Part21.all case4RowOk = true := by
  simp only [case4RowsForBlock5Part21, List.all_cons, List.all_nil, case4SourceBlock5RowsPart21Item0, case4SourceBlock5RowsPart21Item1, case4SourceBlock5RowsPart21Item2, Bool.true_and]

theorem case4SourceBlock5KeysPart21 :
    case4RowsForBlock5Part21.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,2,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock5KeysPart21Item0 (case4BoolAndTrue case4SourceBlock5KeysPart21Item1 (case4BoolAndTrue case4SourceBlock5KeysPart21Item2 rfl)))

theorem case4SourceBlock5Rows :
    case4RangeCheck case4ActualBlockRowsOK 5 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock5.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock5 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock5RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock5RowsPart0 p hp

theorem case4SourceBlock5Keys :
    case4RangeCheck case4ActualBlockKeysOK 5 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock5 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock5KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock5KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
