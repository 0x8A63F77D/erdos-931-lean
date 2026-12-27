module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock3Enum :
    case4RangeCheck case4RowBlockCheck 3 1 = true :=
  case4BoundedRows_check 3 (by decide +kernel)

private theorem case4SourceBlock3RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry11.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry13.2)))) = true := by decide +kernel

theorem case4SourceBlock3RowsPart0Item0 : case4RowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock3KeysPart0Item0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock3RowsPart0Item1 : case4RowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock3KeysPart0Item1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock3RowsPart0Item2 : case4RowOk ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock3KeysPart0Item2 : decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock3RowsPart0Item3 : case4RowOk ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock3KeysPart0Item3 : decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock3RowsPart0 : case4RowsForBlock3Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part0, List.all_cons, List.all_nil, case4SourceBlock3RowsPart0Item0, case4SourceBlock3RowsPart0Item1, case4SourceBlock3RowsPart0Item2, case4SourceBlock3RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart0 :
    case4RowsForBlock3Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart0Item0 (case4BoolAndTrue case4SourceBlock3KeysPart0Item1 (case4BoolAndTrue case4SourceBlock3KeysPart0Item2 (case4BoolAndTrue case4SourceBlock3KeysPart0Item3 rfl))))

theorem case4SourceBlock3RowsPart1Item0 : case4RowOk ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock3KeysPart1Item0 : decide (((3,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock3RowsPart1Item1 : case4RowOk ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock3KeysPart1Item1 : decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock3RowsPart1Item2 : case4RowOk ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock3KeysPart1Item2 : decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock3RowsPart1Item3 : case4RowOk ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock3KeysPart1Item3 : decide (((3,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock3RowsPart1 : case4RowsForBlock3Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part1, List.all_cons, List.all_nil, case4SourceBlock3RowsPart1Item0, case4SourceBlock3RowsPart1Item1, case4SourceBlock3RowsPart1Item2, case4SourceBlock3RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart1 :
    case4RowsForBlock3Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart1Item0 (case4BoolAndTrue case4SourceBlock3KeysPart1Item1 (case4BoolAndTrue case4SourceBlock3KeysPart1Item2 (case4BoolAndTrue case4SourceBlock3KeysPart1Item3 rfl))))

private theorem case4SourceBlock3RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry64.2))) && (((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry68.2)))) = true := by decide +kernel

theorem case4SourceBlock3RowsPart2Item0 : case4RowOk ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock3KeysPart2Item0 : decide (((3,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock3RowsPart2Item1 : case4RowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock3KeysPart2Item1 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock3RowsPart2Item2 : case4RowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock3KeysPart2Item2 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock3RowsPart2Item3 : case4RowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock3KeysPart2Item3 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock3RowsPart2 : case4RowsForBlock3Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part2, List.all_cons, List.all_nil, case4SourceBlock3RowsPart2Item0, case4SourceBlock3RowsPart2Item1, case4SourceBlock3RowsPart2Item2, case4SourceBlock3RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart2 :
    case4RowsForBlock3Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart2Item0 (case4BoolAndTrue case4SourceBlock3KeysPart2Item1 (case4BoolAndTrue case4SourceBlock3KeysPart2Item2 (case4BoolAndTrue case4SourceBlock3KeysPart2Item3 rfl))))

theorem case4SourceBlock3RowsPart3Item0 : case4RowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock3KeysPart3Item0 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock3RowsPart3Item1 : case4RowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock3KeysPart3Item1 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock3RowsPart3Item2 : case4RowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock3KeysPart3Item2 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock3RowsPart3Item3 : case4RowOk ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock3KeysPart3Item3 : decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock3RowsPart3 : case4RowsForBlock3Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part3, List.all_cons, List.all_nil, case4SourceBlock3RowsPart3Item0, case4SourceBlock3RowsPart3Item1, case4SourceBlock3RowsPart3Item2, case4SourceBlock3RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart3 :
    case4RowsForBlock3Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart3Item0 (case4BoolAndTrue case4SourceBlock3KeysPart3Item1 (case4BoolAndTrue case4SourceBlock3KeysPart3Item2 (case4BoolAndTrue case4SourceBlock3KeysPart3Item3 rfl))))

private theorem case4SourceBlock3RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry80.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry86.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry95.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry69.2))) && (((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry73.2)))) = true := by decide +kernel

theorem case4SourceBlock3RowsPart4Item0 : case4RowOk ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock3KeysPart4Item0 : decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock3RowsPart4Item1 : case4RowOk ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock3KeysPart4Item1 : decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock3RowsPart4Item2 : case4RowOk ((3,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock3KeysPart4Item2 : decide (((3,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95 (by decide))

theorem case4SourceBlock3RowsPart4Item3 : case4RowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock3KeysPart4Item3 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock3RowsPart4 : case4RowsForBlock3Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part4, List.all_cons, List.all_nil, case4SourceBlock3RowsPart4Item0, case4SourceBlock3RowsPart4Item1, case4SourceBlock3RowsPart4Item2, case4SourceBlock3RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart4 :
    case4RowsForBlock3Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart4Item0 (case4BoolAndTrue case4SourceBlock3KeysPart4Item1 (case4BoolAndTrue case4SourceBlock3KeysPart4Item2 (case4BoolAndTrue case4SourceBlock3KeysPart4Item3 rfl))))

theorem case4SourceBlock3RowsPart5Item0 : case4RowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock3KeysPart5Item0 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock3RowsPart5Item1 : case4RowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock3KeysPart5Item1 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock3RowsPart5Item2 : case4RowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock3KeysPart5Item2 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock3RowsPart5Item3 : case4RowOk ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock3KeysPart5Item3 : decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock3RowsPart5 : case4RowsForBlock3Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part5, List.all_cons, List.all_nil, case4SourceBlock3RowsPart5Item0, case4SourceBlock3RowsPart5Item1, case4SourceBlock3RowsPart5Item2, case4SourceBlock3RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart5 :
    case4RowsForBlock3Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart5Item0 (case4BoolAndTrue case4SourceBlock3KeysPart5Item1 (case4BoolAndTrue case4SourceBlock3KeysPart5Item2 (case4BoolAndTrue case4SourceBlock3KeysPart5Item3 rfl))))

private theorem case4SourceBlock3RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry87.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry96.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry74.2))) && (((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry75.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry76.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry82.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry88.2)))) = true := by decide +kernel

theorem case4SourceBlock3RowsPart6Item0 : case4RowOk ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock3KeysPart6Item0 : decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock3RowsPart6Item1 : case4RowOk ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock3KeysPart6Item1 : decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock3RowsPart6Item2 : case4RowOk ((3,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock3KeysPart6Item2 : decide (((3,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96 (by decide))

theorem case4SourceBlock3RowsPart6Item3 : case4RowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock3KeysPart6Item3 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock3RowsPart6 : case4RowsForBlock3Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part6, List.all_cons, List.all_nil, case4SourceBlock3RowsPart6Item0, case4SourceBlock3RowsPart6Item1, case4SourceBlock3RowsPart6Item2, case4SourceBlock3RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart6 :
    case4RowsForBlock3Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart6Item0 (case4BoolAndTrue case4SourceBlock3KeysPart6Item1 (case4BoolAndTrue case4SourceBlock3KeysPart6Item2 (case4BoolAndTrue case4SourceBlock3KeysPart6Item3 rfl))))

theorem case4SourceBlock3RowsPart7Item0 : case4RowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock3KeysPart7Item0 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock3RowsPart7Item1 : case4RowOk ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock3KeysPart7Item1 : decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock3RowsPart7Item2 : case4RowOk ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock3KeysPart7Item2 : decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock3RowsPart7Item3 : case4RowOk ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock3KeysPart7Item3 : decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock3RowsPart7 : case4RowsForBlock3Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part7, List.all_cons, List.all_nil, case4SourceBlock3RowsPart7Item0, case4SourceBlock3RowsPart7Item1, case4SourceBlock3RowsPart7Item2, case4SourceBlock3RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart7 :
    case4RowsForBlock3Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart7Item0 (case4BoolAndTrue case4SourceBlock3KeysPart7Item1 (case4BoolAndTrue case4SourceBlock3KeysPart7Item2 (case4BoolAndTrue case4SourceBlock3KeysPart7Item3 rfl))))

private theorem case4SourceBlock3RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry97.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry77.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry89.2))) && (((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry98.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry90.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry99.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry91.2)))) = true := by decide +kernel

theorem case4SourceBlock3RowsPart8Item0 : case4RowOk ((3,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock3KeysPart8Item0 : decide (((3,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97 (by decide))

theorem case4SourceBlock3RowsPart8Item1 : case4RowOk ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock3KeysPart8Item1 : decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock3RowsPart8Item2 : case4RowOk ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock3KeysPart8Item2 : decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock3RowsPart8Item3 : case4RowOk ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock3KeysPart8Item3 : decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock3RowsPart8 : case4RowsForBlock3Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part8, List.all_cons, List.all_nil, case4SourceBlock3RowsPart8Item0, case4SourceBlock3RowsPart8Item1, case4SourceBlock3RowsPart8Item2, case4SourceBlock3RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart8 :
    case4RowsForBlock3Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart8Item0 (case4BoolAndTrue case4SourceBlock3KeysPart8Item1 (case4BoolAndTrue case4SourceBlock3KeysPart8Item2 (case4BoolAndTrue case4SourceBlock3KeysPart8Item3 rfl))))

theorem case4SourceBlock3RowsPart9Item0 : case4RowOk ((3,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock3KeysPart9Item0 : decide (((3,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98 (by decide))

theorem case4SourceBlock3RowsPart9Item1 : case4RowOk ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock3KeysPart9Item1 : decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock3RowsPart9Item2 : case4RowOk ((3,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock3KeysPart9Item2 : decide (((3,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99 (by decide))

theorem case4SourceBlock3RowsPart9Item3 : case4RowOk ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock3KeysPart9Item3 : decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock3RowsPart9 : case4RowsForBlock3Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part9, List.all_cons, List.all_nil, case4SourceBlock3RowsPart9Item0, case4SourceBlock3RowsPart9Item1, case4SourceBlock3RowsPart9Item2, case4SourceBlock3RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart9 :
    case4RowsForBlock3Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart9Item0 (case4BoolAndTrue case4SourceBlock3KeysPart9Item1 (case4BoolAndTrue case4SourceBlock3KeysPart9Item2 (case4BoolAndTrue case4SourceBlock3KeysPart9Item3 rfl))))

private theorem case4SourceBlock3RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry92.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry100.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry101.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry102.2))) && (((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry103.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry78.2)) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry79.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry84.2)))) = true := by decide +kernel

theorem case4SourceBlock3RowsPart10Item0 : case4RowOk ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock3KeysPart10Item0 : decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock3RowsPart10Item1 : case4RowOk ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock3KeysPart10Item1 : decide (((3,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock3RowsPart10Item2 : case4RowOk ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock3KeysPart10Item2 : decide (((3,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock3RowsPart10Item3 : case4RowOk ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock3KeysPart10Item3 : decide (((3,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock3RowsPart10 : case4RowsForBlock3Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part10, List.all_cons, List.all_nil, case4SourceBlock3RowsPart10Item0, case4SourceBlock3RowsPart10Item1, case4SourceBlock3RowsPart10Item2, case4SourceBlock3RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart10 :
    case4RowsForBlock3Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart10Item0 (case4BoolAndTrue case4SourceBlock3KeysPart10Item1 (case4BoolAndTrue case4SourceBlock3KeysPart10Item2 (case4BoolAndTrue case4SourceBlock3KeysPart10Item3 rfl))))

theorem case4SourceBlock3RowsPart11Item0 : case4RowOk ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock3KeysPart11Item0 : decide (((3,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock3RowsPart11Item1 : case4RowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock3KeysPart11Item1 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock3RowsPart11Item2 : case4RowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock3KeysPart11Item2 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock3RowsPart11Item3 : case4RowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock3KeysPart11Item3 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock3RowsPart11 : case4RowsForBlock3Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part11, List.all_cons, List.all_nil, case4SourceBlock3RowsPart11Item0, case4SourceBlock3RowsPart11Item1, case4SourceBlock3RowsPart11Item2, case4SourceBlock3RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart11 :
    case4RowsForBlock3Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart11Item0 (case4BoolAndTrue case4SourceBlock3KeysPart11Item1 (case4BoolAndTrue case4SourceBlock3KeysPart11Item2 (case4BoolAndTrue case4SourceBlock3KeysPart11Item3 rfl))))

private theorem case4SourceBlock3RowsPart12Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry93.2) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry104.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry85.2))) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry94.2) && ((sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry105.2) && (sparseRow (case4LookupBlock case4BlockCache 3) case4BEntry106.2)))) = true := by decide +kernel

theorem case4SourceBlock3RowsPart12Item0 : case4RowOk ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart12Item0_batch).1).1)
theorem case4SourceBlock3KeysPart12Item0 : decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93 (by decide))

theorem case4SourceBlock3RowsPart12Item1 : case4RowOk ((3,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock3KeysPart12Item1 : decide (((3,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104 (by decide))

theorem case4SourceBlock3RowsPart12Item2 : case4RowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock3KeysPart12Item2 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock3RowsPart12Item3 : case4RowOk ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart12Item0_batch).2).1)
theorem case4SourceBlock3KeysPart12Item3 : decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94 (by decide))

theorem case4SourceBlock3RowsPart12 : case4RowsForBlock3Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part12, List.all_cons, List.all_nil, case4SourceBlock3RowsPart12Item0, case4SourceBlock3RowsPart12Item1, case4SourceBlock3RowsPart12Item2, case4SourceBlock3RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock3KeysPart12 :
    case4RowsForBlock3Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart12Item0 (case4BoolAndTrue case4SourceBlock3KeysPart12Item1 (case4BoolAndTrue case4SourceBlock3KeysPart12Item2 (case4BoolAndTrue case4SourceBlock3KeysPart12Item3 rfl))))

theorem case4SourceBlock3RowsPart13Item0 : case4RowOk ((3,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock3KeysPart13Item0 : decide (((3,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105 (by decide))

theorem case4SourceBlock3RowsPart13Item1 : case4RowOk ((3,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((3,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock3RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock3KeysPart13Item1 : decide (((3,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((3,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106 (by decide))

theorem case4SourceBlock3RowsPart13 : case4RowsForBlock3Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock3Part13, List.all_cons, List.all_nil, case4SourceBlock3RowsPart13Item0, case4SourceBlock3RowsPart13Item1, Bool.true_and]

theorem case4SourceBlock3KeysPart13 :
    case4RowsForBlock3Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock3KeysPart13Item0 (case4BoolAndTrue case4SourceBlock3KeysPart13Item1 rfl))

theorem case4SourceBlock3Rows :
    case4RangeCheck case4ActualBlockRowsOK 3 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock3.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock3 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock3RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock3RowsPart0 p hp

theorem case4SourceBlock3Keys :
    case4RangeCheck case4ActualBlockKeysOK 3 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock3 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock3KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock3KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
