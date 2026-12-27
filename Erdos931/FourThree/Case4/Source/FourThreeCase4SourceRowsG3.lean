module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock4Enum :
    case4RangeCheck case4RowBlockCheck 4 1 = true :=
  case4BoundedRows_check 4 (by decide +kernel)

private theorem case4SourceBlock4RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry11.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry65.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart0Item0 : case4RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart0Item0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock4RowsPart0Item1 : case4RowOk ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart0Item1 : decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock4RowsPart0Item2 : case4RowOk ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart0Item2 : decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock4RowsPart0Item3 : case4RowOk ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart0Item3 : decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock4RowsPart0 : case4RowsForBlock4Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part0, List.all_cons, List.all_nil, case4SourceBlock4RowsPart0Item0, case4SourceBlock4RowsPart0Item1, case4SourceBlock4RowsPart0Item2, case4SourceBlock4RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart0 :
    case4RowsForBlock4Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart0Item0 (case4BoolAndTrue case4SourceBlock4KeysPart0Item1 (case4BoolAndTrue case4SourceBlock4KeysPart0Item2 (case4BoolAndTrue case4SourceBlock4KeysPart0Item3 rfl))))

theorem case4SourceBlock4RowsPart1Item0 : case4RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart1Item0 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock4RowsPart1Item1 : case4RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart1Item1 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock4RowsPart1Item2 : case4RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart1Item2 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock4RowsPart1Item3 : case4RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart1Item3 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock4RowsPart1 : case4RowsForBlock4Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part1, List.all_cons, List.all_nil, case4SourceBlock4RowsPart1Item0, case4SourceBlock4RowsPart1Item1, case4SourceBlock4RowsPart1Item2, case4SourceBlock4RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart1 :
    case4RowsForBlock4Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart1Item0 (case4BoolAndTrue case4SourceBlock4KeysPart1Item1 (case4BoolAndTrue case4SourceBlock4KeysPart1Item2 (case4BoolAndTrue case4SourceBlock4KeysPart1Item3 rfl))))

private theorem case4SourceBlock4RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry80.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry86.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry95.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry107.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry69.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart2Item0 : case4RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart2Item0 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock4RowsPart2Item1 : case4RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart2Item1 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock4RowsPart2Item2 : case4RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart2Item2 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock4RowsPart2Item3 : case4RowOk ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart2Item3 : decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock4RowsPart2 : case4RowsForBlock4Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part2, List.all_cons, List.all_nil, case4SourceBlock4RowsPart2Item0, case4SourceBlock4RowsPart2Item1, case4SourceBlock4RowsPart2Item2, case4SourceBlock4RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart2 :
    case4RowsForBlock4Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart2Item0 (case4BoolAndTrue case4SourceBlock4KeysPart2Item1 (case4BoolAndTrue case4SourceBlock4KeysPart2Item2 (case4BoolAndTrue case4SourceBlock4KeysPart2Item3 rfl))))

theorem case4SourceBlock4RowsPart3Item0 : case4RowOk ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart3Item0 : decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock4RowsPart3Item1 : case4RowOk ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart3Item1 : decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95 (by decide))

theorem case4SourceBlock4RowsPart3Item2 : case4RowOk ((4,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry107 case4BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart3Item2 : decide (((4,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry107 case4BEntryMem107 (by decide))

theorem case4SourceBlock4RowsPart3Item3 : case4RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart3Item3 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock4RowsPart3 : case4RowsForBlock4Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part3, List.all_cons, List.all_nil, case4SourceBlock4RowsPart3Item0, case4SourceBlock4RowsPart3Item1, case4SourceBlock4RowsPart3Item2, case4SourceBlock4RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart3 :
    case4RowsForBlock4Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart3Item0 (case4BoolAndTrue case4SourceBlock4KeysPart3Item1 (case4BoolAndTrue case4SourceBlock4KeysPart3Item2 (case4BoolAndTrue case4SourceBlock4KeysPart3Item3 rfl))))

private theorem case4SourceBlock4RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry73.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry87.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry96.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry108.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart4Item0 : case4RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart4Item0 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock4RowsPart4Item1 : case4RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart4Item1 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock4RowsPart4Item2 : case4RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart4Item2 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock4RowsPart4Item3 : case4RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart4Item3 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock4RowsPart4 : case4RowsForBlock4Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part4, List.all_cons, List.all_nil, case4SourceBlock4RowsPart4Item0, case4SourceBlock4RowsPart4Item1, case4SourceBlock4RowsPart4Item2, case4SourceBlock4RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart4 :
    case4RowsForBlock4Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart4Item0 (case4BoolAndTrue case4SourceBlock4KeysPart4Item1 (case4BoolAndTrue case4SourceBlock4KeysPart4Item2 (case4BoolAndTrue case4SourceBlock4KeysPart4Item3 rfl))))

theorem case4SourceBlock4RowsPart5Item0 : case4RowOk ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart5Item0 : decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock4RowsPart5Item1 : case4RowOk ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart5Item1 : decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock4RowsPart5Item2 : case4RowOk ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart5Item2 : decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96 (by decide))

theorem case4SourceBlock4RowsPart5Item3 : case4RowOk ((4,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry108 case4BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart5Item3 : decide (((4,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry108 case4BEntryMem108 (by decide))

theorem case4SourceBlock4RowsPart5 : case4RowsForBlock4Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part5, List.all_cons, List.all_nil, case4SourceBlock4RowsPart5Item0, case4SourceBlock4RowsPart5Item1, case4SourceBlock4RowsPart5Item2, case4SourceBlock4RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart5 :
    case4RowsForBlock4Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart5Item0 (case4BoolAndTrue case4SourceBlock4KeysPart5Item1 (case4BoolAndTrue case4SourceBlock4KeysPart5Item2 (case4BoolAndTrue case4SourceBlock4KeysPart5Item3 rfl))))

private theorem case4SourceBlock4RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry75.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry82.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry88.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry97.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry109.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry77.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart6Item0 : case4RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart6Item0 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock4RowsPart6Item1 : case4RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart6Item1 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock4RowsPart6Item2 : case4RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart6Item2 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock4RowsPart6Item3 : case4RowOk ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart6Item3 : decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock4RowsPart6 : case4RowsForBlock4Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part6, List.all_cons, List.all_nil, case4SourceBlock4RowsPart6Item0, case4SourceBlock4RowsPart6Item1, case4SourceBlock4RowsPart6Item2, case4SourceBlock4RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart6 :
    case4RowsForBlock4Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart6Item0 (case4BoolAndTrue case4SourceBlock4KeysPart6Item1 (case4BoolAndTrue case4SourceBlock4KeysPart6Item2 (case4BoolAndTrue case4SourceBlock4KeysPart6Item3 rfl))))

theorem case4SourceBlock4RowsPart7Item0 : case4RowOk ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart7Item0 : decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock4RowsPart7Item1 : case4RowOk ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart7Item1 : decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97 (by decide))

theorem case4SourceBlock4RowsPart7Item2 : case4RowOk ((4,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry109 case4BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart7Item2 : decide (((4,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry109 case4BEntryMem109 (by decide))

theorem case4SourceBlock4RowsPart7Item3 : case4RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart7Item3 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock4RowsPart7 : case4RowsForBlock4Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part7, List.all_cons, List.all_nil, case4SourceBlock4RowsPart7Item0, case4SourceBlock4RowsPart7Item1, case4SourceBlock4RowsPart7Item2, case4SourceBlock4RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart7 :
    case4RowsForBlock4Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart7Item0 (case4BoolAndTrue case4SourceBlock4KeysPart7Item1 (case4BoolAndTrue case4SourceBlock4KeysPart7Item2 (case4BoolAndTrue case4SourceBlock4KeysPart7Item3 rfl))))

private theorem case4SourceBlock4RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry89.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry98.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry110.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry90.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry99.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry111.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry112.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart8Item0 : case4RowOk ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart8Item0 : decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock4RowsPart8Item1 : case4RowOk ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart8Item1 : decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock4RowsPart8Item2 : case4RowOk ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart8Item2 : decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98 (by decide))

theorem case4SourceBlock4RowsPart8Item3 : case4RowOk ((4,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry110 case4BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart8Item3 : decide (((4,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry110 case4BEntryMem110 (by decide))

theorem case4SourceBlock4RowsPart8 : case4RowsForBlock4Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part8, List.all_cons, List.all_nil, case4SourceBlock4RowsPart8Item0, case4SourceBlock4RowsPart8Item1, case4SourceBlock4RowsPart8Item2, case4SourceBlock4RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart8 :
    case4RowsForBlock4Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart8Item0 (case4BoolAndTrue case4SourceBlock4KeysPart8Item1 (case4BoolAndTrue case4SourceBlock4KeysPart8Item2 (case4BoolAndTrue case4SourceBlock4KeysPart8Item3 rfl))))

theorem case4SourceBlock4RowsPart9Item0 : case4RowOk ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart9Item0 : decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock4RowsPart9Item1 : case4RowOk ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart9Item1 : decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99 (by decide))

theorem case4SourceBlock4RowsPart9Item2 : case4RowOk ((4,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry111 case4BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart9Item2 : decide (((4,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry111 case4BEntryMem111 (by decide))

theorem case4SourceBlock4RowsPart9Item3 : case4RowOk ((4,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry112 case4BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart9Item3 : decide (((4,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry112 case4BEntryMem112 (by decide))

theorem case4SourceBlock4RowsPart9 : case4RowsForBlock4Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part9, List.all_cons, List.all_nil, case4SourceBlock4RowsPart9Item0, case4SourceBlock4RowsPart9Item1, case4SourceBlock4RowsPart9Item2, case4SourceBlock4RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart9 :
    case4RowsForBlock4Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart9Item0 (case4BoolAndTrue case4SourceBlock4KeysPart9Item1 (case4BoolAndTrue case4SourceBlock4KeysPart9Item2 (case4BoolAndTrue case4SourceBlock4KeysPart9Item3 rfl))))

private theorem case4SourceBlock4RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry92.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry101.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry113.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry114.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry102.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry103.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart10Item0 : case4RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart10Item0 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock4RowsPart10Item1 : case4RowOk ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart10Item1 : decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock4RowsPart10Item2 : case4RowOk ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart10Item2 : decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock4RowsPart10Item3 : case4RowOk ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart10Item3 : decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock4RowsPart10 : case4RowsForBlock4Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part10, List.all_cons, List.all_nil, case4SourceBlock4RowsPart10Item0, case4SourceBlock4RowsPart10Item1, case4SourceBlock4RowsPart10Item2, case4SourceBlock4RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart10 :
    case4RowsForBlock4Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart10Item0 (case4BoolAndTrue case4SourceBlock4KeysPart10Item1 (case4BoolAndTrue case4SourceBlock4KeysPart10Item2 (case4BoolAndTrue case4SourceBlock4KeysPart10Item3 rfl))))

theorem case4SourceBlock4RowsPart11Item0 : case4RowOk ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart11Item0 : decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113 (by decide))

theorem case4SourceBlock4RowsPart11Item1 : case4RowOk ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart11Item1 : decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114 (by decide))

theorem case4SourceBlock4RowsPart11Item2 : case4RowOk ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart11Item2 : decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock4RowsPart11Item3 : case4RowOk ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart11Item3 : decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock4RowsPart11 : case4RowsForBlock4Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part11, List.all_cons, List.all_nil, case4SourceBlock4RowsPart11Item0, case4SourceBlock4RowsPart11Item1, case4SourceBlock4RowsPart11Item2, case4SourceBlock4RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart11 :
    case4RowsForBlock4Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart11Item0 (case4BoolAndTrue case4SourceBlock4KeysPart11Item1 (case4BoolAndTrue case4SourceBlock4KeysPart11Item2 (case4BoolAndTrue case4SourceBlock4KeysPart11Item3 rfl))))

private theorem case4SourceBlock4RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry115.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry116.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry117.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry118.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry119.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry78.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry79.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry84.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart12Item0 : case4RowOk ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart12Item0 : decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115 (by decide))

theorem case4SourceBlock4RowsPart12Item1 : case4RowOk ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart12Item1 : decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116 (by decide))

theorem case4SourceBlock4RowsPart12Item2 : case4RowOk ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart12Item2 : decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117 (by decide))

theorem case4SourceBlock4RowsPart12Item3 : case4RowOk ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart12Item3 : decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118 (by decide))

theorem case4SourceBlock4RowsPart12 : case4RowsForBlock4Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part12, List.all_cons, List.all_nil, case4SourceBlock4RowsPart12Item0, case4SourceBlock4RowsPart12Item1, case4SourceBlock4RowsPart12Item2, case4SourceBlock4RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart12 :
    case4RowsForBlock4Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart12Item0 (case4BoolAndTrue case4SourceBlock4KeysPart12Item1 (case4BoolAndTrue case4SourceBlock4KeysPart12Item2 (case4BoolAndTrue case4SourceBlock4KeysPart12Item3 rfl))))

theorem case4SourceBlock4RowsPart13Item0 : case4RowOk ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart13Item0 : decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119 (by decide))

theorem case4SourceBlock4RowsPart13Item1 : case4RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart13Item1 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock4RowsPart13Item2 : case4RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart13Item2 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock4RowsPart13Item3 : case4RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart13Item3 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock4RowsPart13 : case4RowsForBlock4Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part13, List.all_cons, List.all_nil, case4SourceBlock4RowsPart13Item0, case4SourceBlock4RowsPart13Item1, case4SourceBlock4RowsPart13Item2, case4SourceBlock4RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart13 :
    case4RowsForBlock4Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart13Item0 (case4BoolAndTrue case4SourceBlock4KeysPart13Item1 (case4BoolAndTrue case4SourceBlock4KeysPart13Item2 (case4BoolAndTrue case4SourceBlock4KeysPart13Item3 rfl))))

private theorem case4SourceBlock4RowsPart14Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry93.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry104.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry120.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry85.2))) && (((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry94.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry105.2)) && ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry121.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry106.2)))) = true := by decide +kernel

theorem case4SourceBlock4RowsPart14Item0 : case4RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).1).1).1)
theorem case4SourceBlock4KeysPart14Item0 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93 (by decide))

theorem case4SourceBlock4RowsPart14Item1 : case4RowOk ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).1).1).2)
theorem case4SourceBlock4KeysPart14Item1 : decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104 (by decide))

theorem case4SourceBlock4RowsPart14Item2 : case4RowOk ((4,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry120 case4BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).1).2).1)
theorem case4SourceBlock4KeysPart14Item2 : decide (((4,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry120 case4BEntryMem120 (by decide))

theorem case4SourceBlock4RowsPart14Item3 : case4RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).1).2).2)
theorem case4SourceBlock4KeysPart14Item3 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock4RowsPart14 : case4RowsForBlock4Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part14, List.all_cons, List.all_nil, case4SourceBlock4RowsPart14Item0, case4SourceBlock4RowsPart14Item1, case4SourceBlock4RowsPart14Item2, case4SourceBlock4RowsPart14Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart14 :
    case4RowsForBlock4Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart14Item0 (case4BoolAndTrue case4SourceBlock4KeysPart14Item1 (case4BoolAndTrue case4SourceBlock4KeysPart14Item2 (case4BoolAndTrue case4SourceBlock4KeysPart14Item3 rfl))))

theorem case4SourceBlock4RowsPart15Item0 : case4RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).2).1).1)
theorem case4SourceBlock4KeysPart15Item0 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94 (by decide))

theorem case4SourceBlock4RowsPart15Item1 : case4RowOk ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).2).1).2)
theorem case4SourceBlock4KeysPart15Item1 : decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105 (by decide))

theorem case4SourceBlock4RowsPart15Item2 : case4RowOk ((4,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry121 case4BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).2).2).1)
theorem case4SourceBlock4KeysPart15Item2 : decide (((4,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry121 case4BEntryMem121 (by decide))

theorem case4SourceBlock4RowsPart15Item3 : case4RowOk ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock4RowsPart14Item0_batch).2).2).2)
theorem case4SourceBlock4KeysPart15Item3 : decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106 (by decide))

theorem case4SourceBlock4RowsPart15 : case4RowsForBlock4Part15.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part15, List.all_cons, List.all_nil, case4SourceBlock4RowsPart15Item0, case4SourceBlock4RowsPart15Item1, case4SourceBlock4RowsPart15Item2, case4SourceBlock4RowsPart15Item3, Bool.true_and]

theorem case4SourceBlock4KeysPart15 :
    case4RowsForBlock4Part15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart15Item0 (case4BoolAndTrue case4SourceBlock4KeysPart15Item1 (case4BoolAndTrue case4SourceBlock4KeysPart15Item2 (case4BoolAndTrue case4SourceBlock4KeysPart15Item3 rfl))))

private theorem case4SourceBlock4RowsPart16Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry122.2) && (sparseRow (case4LookupBlock case4BlockCache 4) case4BEntry123.2)) = true := by decide +kernel

theorem case4SourceBlock4RowsPart16Item0 : case4RowOk ((4,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry122 case4BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock4RowsPart16Item0_batch).1)
theorem case4SourceBlock4KeysPart16Item0 : decide (((4,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry122 case4BEntryMem122 (by decide))

theorem case4SourceBlock4RowsPart16Item1 : case4RowOk ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry123 case4BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock4RowsPart16Item0_batch).2)
theorem case4SourceBlock4KeysPart16Item1 : decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry123 case4BEntryMem123 (by decide))

theorem case4SourceBlock4RowsPart16 : case4RowsForBlock4Part16.all case4RowOk = true := by
  simp only [case4RowsForBlock4Part16, List.all_cons, List.all_nil, case4SourceBlock4RowsPart16Item0, case4SourceBlock4RowsPart16Item1, Bool.true_and]

theorem case4SourceBlock4KeysPart16 :
    case4RowsForBlock4Part16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock4KeysPart16Item0 (case4BoolAndTrue case4SourceBlock4KeysPart16Item1 rfl))

theorem case4SourceBlock4Rows :
    case4RangeCheck case4ActualBlockRowsOK 4 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock4.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock4RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock4RowsPart0 p hp

theorem case4SourceBlock4Keys :
    case4RangeCheck case4ActualBlockKeysOK 4 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock4KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock4KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
