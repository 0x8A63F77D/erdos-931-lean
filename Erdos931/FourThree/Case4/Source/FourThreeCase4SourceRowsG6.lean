module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock8Enum :
    case4RangeCheck case4RowBlockCheck 8 1 = true :=
  case4BoundedRows_check 8 (by decide +kernel)

private theorem case4SourceBlock8RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry12.2)))) = true := by decide +kernel

theorem case4SourceBlock8RowsPart0Item0 : case4RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock8KeysPart0Item0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock8RowsPart0Item1 : case4RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock8KeysPart0Item1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock8RowsPart0Item2 : case4RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock8KeysPart0Item2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock8RowsPart0Item3 : case4RowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock8KeysPart0Item3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock8RowsPart0 : case4RowsForBlock8Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part0, List.all_cons, List.all_nil, case4SourceBlock8RowsPart0Item0, case4SourceBlock8RowsPart0Item1, case4SourceBlock8RowsPart0Item2, case4SourceBlock8RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart0 :
    case4RowsForBlock8Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart0Item0 (case4BoolAndTrue case4SourceBlock8KeysPart0Item1 (case4BoolAndTrue case4SourceBlock8KeysPart0Item2 (case4BoolAndTrue case4SourceBlock8KeysPart0Item3 rfl))))

theorem case4SourceBlock8RowsPart1Item0 : case4RowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock8KeysPart1Item0 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock8RowsPart1Item1 : case4RowOk ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock8KeysPart1Item1 : decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock8RowsPart1Item2 : case4RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock8KeysPart1Item2 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock8RowsPart1Item3 : case4RowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock8KeysPart1Item3 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock8RowsPart1 : case4RowsForBlock8Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part1, List.all_cons, List.all_nil, case4SourceBlock8RowsPart1Item0, case4SourceBlock8RowsPart1Item1, case4SourceBlock8RowsPart1Item2, case4SourceBlock8RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart1 :
    case4RowsForBlock8Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart1Item0 (case4BoolAndTrue case4SourceBlock8KeysPart1Item1 (case4BoolAndTrue case4SourceBlock8KeysPart1Item2 (case4BoolAndTrue case4SourceBlock8KeysPart1Item3 rfl))))

private theorem case4SourceBlock8RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry13.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry14.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry21.2))) && (((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry65.2)))) = true := by decide +kernel

theorem case4SourceBlock8RowsPart2Item0 : case4RowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock8KeysPart2Item0 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock8RowsPart2Item1 : case4RowOk ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock8KeysPart2Item1 : decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock8RowsPart2Item2 : case4RowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock8KeysPart2Item2 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock8RowsPart2Item3 : case4RowOk ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock8KeysPart2Item3 : decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock8RowsPart2 : case4RowsForBlock8Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part2, List.all_cons, List.all_nil, case4SourceBlock8RowsPart2Item0, case4SourceBlock8RowsPart2Item1, case4SourceBlock8RowsPart2Item2, case4SourceBlock8RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart2 :
    case4RowsForBlock8Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart2Item0 (case4BoolAndTrue case4SourceBlock8KeysPart2Item1 (case4BoolAndTrue case4SourceBlock8KeysPart2Item2 (case4BoolAndTrue case4SourceBlock8KeysPart2Item3 rfl))))

theorem case4SourceBlock8RowsPart3Item0 : case4RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock8KeysPart3Item0 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock8RowsPart3Item1 : case4RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock8KeysPart3Item1 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock8RowsPart3Item2 : case4RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock8KeysPart3Item2 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock8RowsPart3Item3 : case4RowOk ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock8KeysPart3Item3 : decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock8RowsPart3 : case4RowsForBlock8Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part3, List.all_cons, List.all_nil, case4SourceBlock8RowsPart3Item0, case4SourceBlock8RowsPart3Item1, case4SourceBlock8RowsPart3Item2, case4SourceBlock8RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart3 :
    case4RowsForBlock8Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart3Item0 (case4BoolAndTrue case4SourceBlock8KeysPart3Item1 (case4BoolAndTrue case4SourceBlock8KeysPart3Item2 (case4BoolAndTrue case4SourceBlock8KeysPart3Item3 rfl))))

private theorem case4SourceBlock8RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry80.2))) && (((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry70.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry72.2)))) = true := by decide +kernel

theorem case4SourceBlock8RowsPart4Item0 : case4RowOk ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock8KeysPart4Item0 : decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock8RowsPart4Item1 : case4RowOk ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock8KeysPart4Item1 : decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock8RowsPart4Item2 : case4RowOk ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock8KeysPart4Item2 : decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock8RowsPart4Item3 : case4RowOk ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock8KeysPart4Item3 : decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock8RowsPart4 : case4RowsForBlock8Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part4, List.all_cons, List.all_nil, case4SourceBlock8RowsPart4Item0, case4SourceBlock8RowsPart4Item1, case4SourceBlock8RowsPart4Item2, case4SourceBlock8RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart4 :
    case4RowsForBlock8Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart4Item0 (case4BoolAndTrue case4SourceBlock8KeysPart4Item1 (case4BoolAndTrue case4SourceBlock8KeysPart4Item2 (case4BoolAndTrue case4SourceBlock8KeysPart4Item3 rfl))))

theorem case4SourceBlock8RowsPart5Item0 : case4RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock8KeysPart5Item0 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock8RowsPart5Item1 : case4RowOk ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock8KeysPart5Item1 : decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock8RowsPart5Item2 : case4RowOk ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock8KeysPart5Item2 : decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock8RowsPart5Item3 : case4RowOk ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock8KeysPart5Item3 : decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock8RowsPart5 : case4RowsForBlock8Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part5, List.all_cons, List.all_nil, case4SourceBlock8RowsPart5Item0, case4SourceBlock8RowsPart5Item1, case4SourceBlock8RowsPart5Item2, case4SourceBlock8RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart5 :
    case4RowsForBlock8Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart5Item0 (case4BoolAndTrue case4SourceBlock8KeysPart5Item1 (case4BoolAndTrue case4SourceBlock8KeysPart5Item2 (case4BoolAndTrue case4SourceBlock8KeysPart5Item3 rfl))))

private theorem case4SourceBlock8RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry81.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry75.2))) && (((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry82.2)) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry83.2)))) = true := by decide +kernel

theorem case4SourceBlock8RowsPart6Item0 : case4RowOk ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock8KeysPart6Item0 : decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock8RowsPart6Item1 : case4RowOk ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock8KeysPart6Item1 : decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock8RowsPart6Item2 : case4RowOk ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock8KeysPart6Item2 : decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock8RowsPart6Item3 : case4RowOk ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock8KeysPart6Item3 : decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock8RowsPart6 : case4RowsForBlock8Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part6, List.all_cons, List.all_nil, case4SourceBlock8RowsPart6Item0, case4SourceBlock8RowsPart6Item1, case4SourceBlock8RowsPart6Item2, case4SourceBlock8RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart6 :
    case4RowsForBlock8Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart6Item0 (case4BoolAndTrue case4SourceBlock8KeysPart6Item1 (case4BoolAndTrue case4SourceBlock8KeysPart6Item2 (case4BoolAndTrue case4SourceBlock8KeysPart6Item3 rfl))))

theorem case4SourceBlock8RowsPart7Item0 : case4RowOk ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock8KeysPart7Item0 : decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock8RowsPart7Item1 : case4RowOk ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock8KeysPart7Item1 : decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock8RowsPart7Item2 : case4RowOk ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock8KeysPart7Item2 : decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock8RowsPart7Item3 : case4RowOk ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock8KeysPart7Item3 : decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock8RowsPart7 : case4RowsForBlock8Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part7, List.all_cons, List.all_nil, case4SourceBlock8RowsPart7Item0, case4SourceBlock8RowsPart7Item1, case4SourceBlock8RowsPart7Item2, case4SourceBlock8RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock8KeysPart7 :
    case4RowsForBlock8Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart7Item0 (case4BoolAndTrue case4SourceBlock8KeysPart7Item1 (case4BoolAndTrue case4SourceBlock8KeysPart7Item2 (case4BoolAndTrue case4SourceBlock8KeysPart7Item3 rfl))))

private theorem case4SourceBlock8RowsPart8Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry91.2) && ((sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry78.2) && (sparseRow (case4LookupBlock case4BlockCache 8) case4BEntry79.2))) = true := by decide +kernel

theorem case4SourceBlock8RowsPart8Item0 : case4RowOk ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock8RowsPart8Item0_batch).1)
theorem case4SourceBlock8KeysPart8Item0 : decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock8RowsPart8Item1 : case4RowOk ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart8Item0_batch).2).1)
theorem case4SourceBlock8KeysPart8Item1 : decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock8RowsPart8Item2 : case4RowOk ((8,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((8,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock8RowsPart8Item0_batch).2).2)
theorem case4SourceBlock8KeysPart8Item2 : decide (((8,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((8,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock8RowsPart8 : case4RowsForBlock8Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock8Part8, List.all_cons, List.all_nil, case4SourceBlock8RowsPart8Item0, case4SourceBlock8RowsPart8Item1, case4SourceBlock8RowsPart8Item2, Bool.true_and]

theorem case4SourceBlock8KeysPart8 :
    case4RowsForBlock8Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((8,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock8KeysPart8Item0 (case4BoolAndTrue case4SourceBlock8KeysPart8Item1 (case4BoolAndTrue case4SourceBlock8KeysPart8Item2 rfl)))

theorem case4SourceBlock8Rows :
    case4RangeCheck case4ActualBlockRowsOK 8 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock8.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock8RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock8RowsPart0 p hp

theorem case4SourceBlock8Keys :
    case4RangeCheck case4ActualBlockKeysOK 8 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock8KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock8KeysPart0 p hp


theorem case4SourceBlock9Enum :
    case4RangeCheck case4RowBlockCheck 9 1 = true :=
  case4BoundedRows_check 9 (by decide +kernel)

private theorem case4SourceBlock9RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry12.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry63.2)))) = true := by decide +kernel

theorem case4SourceBlock9RowsPart0Item0 : case4RowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock9KeysPart0Item0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock9RowsPart0Item1 : case4RowOk ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock9KeysPart0Item1 : decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock9RowsPart0Item2 : case4RowOk ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock9KeysPart0Item2 : decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock9RowsPart0Item3 : case4RowOk ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock9KeysPart0Item3 : decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock9RowsPart0 : case4RowsForBlock9Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part0, List.all_cons, List.all_nil, case4SourceBlock9RowsPart0Item0, case4SourceBlock9RowsPart0Item1, case4SourceBlock9RowsPart0Item2, case4SourceBlock9RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart0 :
    case4RowsForBlock9Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart0Item0 (case4BoolAndTrue case4SourceBlock9KeysPart0Item1 (case4BoolAndTrue case4SourceBlock9KeysPart0Item2 (case4BoolAndTrue case4SourceBlock9KeysPart0Item3 rfl))))

theorem case4SourceBlock9RowsPart1Item0 : case4RowOk ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock9KeysPart1Item0 : decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock9RowsPart1Item1 : case4RowOk ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock9KeysPart1Item1 : decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock9RowsPart1Item2 : case4RowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock9KeysPart1Item2 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock9RowsPart1Item3 : case4RowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock9KeysPart1Item3 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock9RowsPart1 : case4RowsForBlock9Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part1, List.all_cons, List.all_nil, case4SourceBlock9RowsPart1Item0, case4SourceBlock9RowsPart1Item1, case4SourceBlock9RowsPart1Item2, case4SourceBlock9RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart1 :
    case4RowsForBlock9Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart1Item0 (case4BoolAndTrue case4SourceBlock9KeysPart1Item1 (case4BoolAndTrue case4SourceBlock9KeysPart1Item2 (case4BoolAndTrue case4SourceBlock9KeysPart1Item3 rfl))))

private theorem case4SourceBlock9RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry65.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry67.2))) && (((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry80.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry86.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry69.2)))) = true := by decide +kernel

theorem case4SourceBlock9RowsPart2Item0 : case4RowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock9KeysPart2Item0 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock9RowsPart2Item1 : case4RowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock9KeysPart2Item1 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock9RowsPart2Item2 : case4RowOk ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock9KeysPart2Item2 : decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock9RowsPart2Item3 : case4RowOk ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock9KeysPart2Item3 : decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock9RowsPart2 : case4RowsForBlock9Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part2, List.all_cons, List.all_nil, case4SourceBlock9RowsPart2Item0, case4SourceBlock9RowsPart2Item1, case4SourceBlock9RowsPart2Item2, case4SourceBlock9RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart2 :
    case4RowsForBlock9Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart2Item0 (case4BoolAndTrue case4SourceBlock9KeysPart2Item1 (case4BoolAndTrue case4SourceBlock9KeysPart2Item2 (case4BoolAndTrue case4SourceBlock9KeysPart2Item3 rfl))))

theorem case4SourceBlock9RowsPart3Item0 : case4RowOk ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock9KeysPart3Item0 : decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock9RowsPart3Item1 : case4RowOk ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock9KeysPart3Item1 : decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock9RowsPart3Item2 : case4RowOk ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock9KeysPart3Item2 : decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock9RowsPart3Item3 : case4RowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock9KeysPart3Item3 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock9RowsPart3 : case4RowsForBlock9Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part3, List.all_cons, List.all_nil, case4SourceBlock9RowsPart3Item0, case4SourceBlock9RowsPart3Item1, case4SourceBlock9RowsPart3Item2, case4SourceBlock9RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart3 :
    case4RowsForBlock9Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart3Item0 (case4BoolAndTrue case4SourceBlock9KeysPart3Item1 (case4BoolAndTrue case4SourceBlock9KeysPart3Item2 (case4BoolAndTrue case4SourceBlock9KeysPart3Item3 rfl))))

private theorem case4SourceBlock9RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry73.2))) && (((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry87.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry75.2)))) = true := by decide +kernel

theorem case4SourceBlock9RowsPart4Item0 : case4RowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock9KeysPart4Item0 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock9RowsPart4Item1 : case4RowOk ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock9KeysPart4Item1 : decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock9RowsPart4Item2 : case4RowOk ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock9KeysPart4Item2 : decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock9RowsPart4Item3 : case4RowOk ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock9KeysPart4Item3 : decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock9RowsPart4 : case4RowsForBlock9Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part4, List.all_cons, List.all_nil, case4SourceBlock9RowsPart4Item0, case4SourceBlock9RowsPart4Item1, case4SourceBlock9RowsPart4Item2, case4SourceBlock9RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart4 :
    case4RowsForBlock9Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart4Item0 (case4BoolAndTrue case4SourceBlock9KeysPart4Item1 (case4BoolAndTrue case4SourceBlock9KeysPart4Item2 (case4BoolAndTrue case4SourceBlock9KeysPart4Item3 rfl))))

theorem case4SourceBlock9RowsPart5Item0 : case4RowOk ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock9KeysPart5Item0 : decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock9RowsPart5Item1 : case4RowOk ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock9KeysPart5Item1 : decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock9RowsPart5Item2 : case4RowOk ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock9KeysPart5Item2 : decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock9RowsPart5Item3 : case4RowOk ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock9KeysPart5Item3 : decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock9RowsPart5 : case4RowsForBlock9Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part5, List.all_cons, List.all_nil, case4SourceBlock9RowsPart5Item0, case4SourceBlock9RowsPart5Item1, case4SourceBlock9RowsPart5Item2, case4SourceBlock9RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart5 :
    case4RowsForBlock9Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart5Item0 (case4BoolAndTrue case4SourceBlock9KeysPart5Item1 (case4BoolAndTrue case4SourceBlock9KeysPart5Item2 (case4BoolAndTrue case4SourceBlock9KeysPart5Item3 rfl))))

private theorem case4SourceBlock9RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry82.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry88.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry77.2))) && (((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry89.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry90.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry91.2)))) = true := by decide +kernel

theorem case4SourceBlock9RowsPart6Item0 : case4RowOk ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock9KeysPart6Item0 : decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock9RowsPart6Item1 : case4RowOk ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock9KeysPart6Item1 : decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock9RowsPart6Item2 : case4RowOk ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock9KeysPart6Item2 : decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock9RowsPart6Item3 : case4RowOk ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock9KeysPart6Item3 : decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock9RowsPart6 : case4RowsForBlock9Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part6, List.all_cons, List.all_nil, case4SourceBlock9RowsPart6Item0, case4SourceBlock9RowsPart6Item1, case4SourceBlock9RowsPart6Item2, case4SourceBlock9RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart6 :
    case4RowsForBlock9Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart6Item0 (case4BoolAndTrue case4SourceBlock9KeysPart6Item1 (case4BoolAndTrue case4SourceBlock9KeysPart6Item2 (case4BoolAndTrue case4SourceBlock9KeysPart6Item3 rfl))))

theorem case4SourceBlock9RowsPart7Item0 : case4RowOk ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock9KeysPart7Item0 : decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock9RowsPart7Item1 : case4RowOk ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock9KeysPart7Item1 : decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock9RowsPart7Item2 : case4RowOk ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock9KeysPart7Item2 : decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock9RowsPart7Item3 : case4RowOk ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock9KeysPart7Item3 : decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock9RowsPart7 : case4RowsForBlock9Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part7, List.all_cons, List.all_nil, case4SourceBlock9RowsPart7Item0, case4SourceBlock9RowsPart7Item1, case4SourceBlock9RowsPart7Item2, case4SourceBlock9RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart7 :
    case4RowsForBlock9Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart7Item0 (case4BoolAndTrue case4SourceBlock9KeysPart7Item1 (case4BoolAndTrue case4SourceBlock9KeysPart7Item2 (case4BoolAndTrue case4SourceBlock9KeysPart7Item3 rfl))))

private theorem case4SourceBlock9RowsPart8Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry92.2) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry102.2))) && (((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry78.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry79.2)) && ((sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry84.2) && (sparseRow (case4LookupBlock case4BlockCache 9) case4BEntry85.2)))) = true := by decide +kernel

theorem case4SourceBlock9RowsPart8Item0 : case4RowOk ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart8Item0_batch).1).1)
theorem case4SourceBlock9KeysPart8Item0 : decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock9RowsPart8Item1 : case4RowOk ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock9KeysPart8Item1 : decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock9RowsPart8Item2 : case4RowOk ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock9KeysPart8Item2 : decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock9RowsPart8Item3 : case4RowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock9KeysPart8Item3 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock9RowsPart8 : case4RowsForBlock9Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part8, List.all_cons, List.all_nil, case4SourceBlock9RowsPart8Item0, case4SourceBlock9RowsPart8Item1, case4SourceBlock9RowsPart8Item2, case4SourceBlock9RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock9KeysPart8 :
    case4RowsForBlock9Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart8Item0 (case4BoolAndTrue case4SourceBlock9KeysPart8Item1 (case4BoolAndTrue case4SourceBlock9KeysPart8Item2 (case4BoolAndTrue case4SourceBlock9KeysPart8Item3 rfl))))

theorem case4SourceBlock9RowsPart9Item0 : case4RowOk ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock9KeysPart9Item0 : decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock9RowsPart9Item1 : case4RowOk ((9,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock9KeysPart9Item1 : decide (((9,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock9RowsPart9Item2 : case4RowOk ((9,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((9,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock9RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock9KeysPart9Item2 : decide (((9,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((9,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock9RowsPart9 : case4RowsForBlock9Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock9Part9, List.all_cons, List.all_nil, case4SourceBlock9RowsPart9Item0, case4SourceBlock9RowsPart9Item1, case4SourceBlock9RowsPart9Item2, Bool.true_and]

theorem case4SourceBlock9KeysPart9 :
    case4RowsForBlock9Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock9KeysPart9Item0 (case4BoolAndTrue case4SourceBlock9KeysPart9Item1 (case4BoolAndTrue case4SourceBlock9KeysPart9Item2 rfl)))

theorem case4SourceBlock9Rows :
    case4RangeCheck case4ActualBlockRowsOK 9 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock9.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock9RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock9RowsPart0 p hp

theorem case4SourceBlock9Keys :
    case4RangeCheck case4ActualBlockKeysOK 9 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock9KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock9KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
