module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock8Enum :
    case7RangeCheck case7RowBlockCheck 8 1 = true :=
  case7BoundedRows_check 8 (by decide +kernel)

private theorem case7SourceBlock8RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry12.2)))) = true := by decide +kernel

theorem case7SourceBlock8RowsPart0Item0 : case7RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock8KeysPart0Item0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock8RowsPart0Item1 : case7RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock8KeysPart0Item1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock8RowsPart0Item2 : case7RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock8KeysPart0Item2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock8RowsPart0Item3 : case7RowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock8KeysPart0Item3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock8RowsPart0 : case7RowsForBlock8Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part0, List.all_cons, List.all_nil, case7SourceBlock8RowsPart0Item0, case7SourceBlock8RowsPart0Item1, case7SourceBlock8RowsPart0Item2, case7SourceBlock8RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart0 :
    case7RowsForBlock8Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart0Item0 (case7BoolAndTrue case7SourceBlock8KeysPart0Item1 (case7BoolAndTrue case7SourceBlock8KeysPart0Item2 (case7BoolAndTrue case7SourceBlock8KeysPart0Item3 rfl))))

theorem case7SourceBlock8RowsPart1Item0 : case7RowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock8KeysPart1Item0 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock8RowsPart1Item1 : case7RowOk ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock8KeysPart1Item1 : decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock8RowsPart1Item2 : case7RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock8KeysPart1Item2 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock8RowsPart1Item3 : case7RowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock8KeysPart1Item3 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock8RowsPart1 : case7RowsForBlock8Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part1, List.all_cons, List.all_nil, case7SourceBlock8RowsPart1Item0, case7SourceBlock8RowsPart1Item1, case7SourceBlock8RowsPart1Item2, case7SourceBlock8RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart1 :
    case7RowsForBlock8Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart1Item0 (case7BoolAndTrue case7SourceBlock8KeysPart1Item1 (case7BoolAndTrue case7SourceBlock8KeysPart1Item2 (case7BoolAndTrue case7SourceBlock8KeysPart1Item3 rfl))))

private theorem case7SourceBlock8RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry13.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry14.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry21.2))) && (((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry68.2)))) = true := by decide +kernel

theorem case7SourceBlock8RowsPart2Item0 : case7RowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock8KeysPart2Item0 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock8RowsPart2Item1 : case7RowOk ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock8KeysPart2Item1 : decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock8RowsPart2Item2 : case7RowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock8KeysPart2Item2 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock8RowsPart2Item3 : case7RowOk ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock8KeysPart2Item3 : decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock8RowsPart2 : case7RowsForBlock8Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part2, List.all_cons, List.all_nil, case7SourceBlock8RowsPart2Item0, case7SourceBlock8RowsPart2Item1, case7SourceBlock8RowsPart2Item2, case7SourceBlock8RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart2 :
    case7RowsForBlock8Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart2Item0 (case7BoolAndTrue case7SourceBlock8KeysPart2Item1 (case7BoolAndTrue case7SourceBlock8KeysPart2Item2 (case7BoolAndTrue case7SourceBlock8KeysPart2Item3 rfl))))

theorem case7SourceBlock8RowsPart3Item0 : case7RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock8KeysPart3Item0 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock8RowsPart3Item1 : case7RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock8KeysPart3Item1 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock8RowsPart3Item2 : case7RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock8KeysPart3Item2 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock8RowsPart3Item3 : case7RowOk ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock8KeysPart3Item3 : decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock8RowsPart3 : case7RowsForBlock8Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part3, List.all_cons, List.all_nil, case7SourceBlock8RowsPart3Item0, case7SourceBlock8RowsPart3Item1, case7SourceBlock8RowsPart3Item2, case7SourceBlock8RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart3 :
    case7RowsForBlock8Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart3Item0 (case7BoolAndTrue case7SourceBlock8KeysPart3Item1 (case7BoolAndTrue case7SourceBlock8KeysPart3Item2 (case7BoolAndTrue case7SourceBlock8KeysPart3Item3 rfl))))

private theorem case7SourceBlock8RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry82.2))) && (((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry73.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry75.2)))) = true := by decide +kernel

theorem case7SourceBlock8RowsPart4Item0 : case7RowOk ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock8KeysPart4Item0 : decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock8RowsPart4Item1 : case7RowOk ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock8KeysPart4Item1 : decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock8RowsPart4Item2 : case7RowOk ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock8KeysPart4Item2 : decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock8RowsPart4Item3 : case7RowOk ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock8KeysPart4Item3 : decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock8RowsPart4 : case7RowsForBlock8Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part4, List.all_cons, List.all_nil, case7SourceBlock8RowsPart4Item0, case7SourceBlock8RowsPart4Item1, case7SourceBlock8RowsPart4Item2, case7SourceBlock8RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart4 :
    case7RowsForBlock8Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart4Item0 (case7BoolAndTrue case7SourceBlock8KeysPart4Item1 (case7BoolAndTrue case7SourceBlock8KeysPart4Item2 (case7BoolAndTrue case7SourceBlock8KeysPart4Item3 rfl))))

theorem case7SourceBlock8RowsPart5Item0 : case7RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock8KeysPart5Item0 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock8RowsPart5Item1 : case7RowOk ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock8KeysPart5Item1 : decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock8RowsPart5Item2 : case7RowOk ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock8KeysPart5Item2 : decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock8RowsPart5Item3 : case7RowOk ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock8KeysPart5Item3 : decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock8RowsPart5 : case7RowsForBlock8Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part5, List.all_cons, List.all_nil, case7SourceBlock8RowsPart5Item0, case7SourceBlock8RowsPart5Item1, case7SourceBlock8RowsPart5Item2, case7SourceBlock8RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart5 :
    case7RowsForBlock8Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart5Item0 (case7BoolAndTrue case7SourceBlock8KeysPart5Item1 (case7BoolAndTrue case7SourceBlock8KeysPart5Item2 (case7BoolAndTrue case7SourceBlock8KeysPart5Item3 rfl))))

private theorem case7SourceBlock8RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry83.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry78.2))) && (((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry84.2)) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry85.2)))) = true := by decide +kernel

theorem case7SourceBlock8RowsPart6Item0 : case7RowOk ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock8KeysPart6Item0 : decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock8RowsPart6Item1 : case7RowOk ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock8KeysPart6Item1 : decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock8RowsPart6Item2 : case7RowOk ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock8KeysPart6Item2 : decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock8RowsPart6Item3 : case7RowOk ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock8KeysPart6Item3 : decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock8RowsPart6 : case7RowsForBlock8Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part6, List.all_cons, List.all_nil, case7SourceBlock8RowsPart6Item0, case7SourceBlock8RowsPart6Item1, case7SourceBlock8RowsPart6Item2, case7SourceBlock8RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart6 :
    case7RowsForBlock8Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart6Item0 (case7BoolAndTrue case7SourceBlock8KeysPart6Item1 (case7BoolAndTrue case7SourceBlock8KeysPart6Item2 (case7BoolAndTrue case7SourceBlock8KeysPart6Item3 rfl))))

theorem case7SourceBlock8RowsPart7Item0 : case7RowOk ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock8KeysPart7Item0 : decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock8RowsPart7Item1 : case7RowOk ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock8KeysPart7Item1 : decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock8RowsPart7Item2 : case7RowOk ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock8KeysPart7Item2 : decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock8RowsPart7Item3 : case7RowOk ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock8KeysPart7Item3 : decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock8RowsPart7 : case7RowsForBlock8Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part7, List.all_cons, List.all_nil, case7SourceBlock8RowsPart7Item0, case7SourceBlock8RowsPart7Item1, case7SourceBlock8RowsPart7Item2, case7SourceBlock8RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock8KeysPart7 :
    case7RowsForBlock8Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart7Item0 (case7BoolAndTrue case7SourceBlock8KeysPart7Item1 (case7BoolAndTrue case7SourceBlock8KeysPart7Item2 (case7BoolAndTrue case7SourceBlock8KeysPart7Item3 rfl))))

private theorem case7SourceBlock8RowsPart8Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry86.2) && ((sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry93.2) && (sparseRow (case7LookupBlock case7BlockCache 8) case7BEntry81.2))) = true := by decide +kernel

theorem case7SourceBlock8RowsPart8Item0 : case7RowOk ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock8RowsPart8Item0_batch).1)
theorem case7SourceBlock8KeysPart8Item0 : decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock8RowsPart8Item1 : case7RowOk ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart8Item0_batch).2).1)
theorem case7SourceBlock8KeysPart8Item1 : decide (((8,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock8RowsPart8Item2 : case7RowOk ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock8RowsPart8Item0_batch).2).2)
theorem case7SourceBlock8KeysPart8Item2 : decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock8RowsPart8 : case7RowsForBlock8Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock8Part8, List.all_cons, List.all_nil, case7SourceBlock8RowsPart8Item0, case7SourceBlock8RowsPart8Item1, case7SourceBlock8RowsPart8Item2, Bool.true_and]

theorem case7SourceBlock8KeysPart8 :
    case7RowsForBlock8Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock8KeysPart8Item0 (case7BoolAndTrue case7SourceBlock8KeysPart8Item1 (case7BoolAndTrue case7SourceBlock8KeysPart8Item2 rfl)))

theorem case7SourceBlock8Rows :
    case7RangeCheck case7ActualBlockRowsOK 8 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock8.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock8RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock8RowsPart0 p hp

theorem case7SourceBlock8Keys :
    case7RangeCheck case7ActualBlockKeysOK 8 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock8KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock8KeysPart0 p hp


theorem case7SourceBlock9Enum :
    case7RangeCheck case7RowBlockCheck 9 1 = true :=
  case7BoundedRows_check 9 (by decide +kernel)

private theorem case7SourceBlock9RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry12.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry66.2)))) = true := by decide +kernel

theorem case7SourceBlock9RowsPart0Item0 : case7RowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock9KeysPart0Item0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock9RowsPart0Item1 : case7RowOk ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock9KeysPart0Item1 : decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock9RowsPart0Item2 : case7RowOk ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock9KeysPart0Item2 : decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock9RowsPart0Item3 : case7RowOk ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock9KeysPart0Item3 : decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock9RowsPart0 : case7RowsForBlock9Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part0, List.all_cons, List.all_nil, case7SourceBlock9RowsPart0Item0, case7SourceBlock9RowsPart0Item1, case7SourceBlock9RowsPart0Item2, case7SourceBlock9RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart0 :
    case7RowsForBlock9Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart0Item0 (case7BoolAndTrue case7SourceBlock9KeysPart0Item1 (case7BoolAndTrue case7SourceBlock9KeysPart0Item2 (case7BoolAndTrue case7SourceBlock9KeysPart0Item3 rfl))))

theorem case7SourceBlock9RowsPart1Item0 : case7RowOk ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock9KeysPart1Item0 : decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock9RowsPart1Item1 : case7RowOk ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock9KeysPart1Item1 : decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock9RowsPart1Item2 : case7RowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock9KeysPart1Item2 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock9RowsPart1Item3 : case7RowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock9KeysPart1Item3 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock9RowsPart1 : case7RowsForBlock9Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part1, List.all_cons, List.all_nil, case7SourceBlock9RowsPart1Item0, case7SourceBlock9RowsPart1Item1, case7SourceBlock9RowsPart1Item2, case7SourceBlock9RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart1 :
    case7RowsForBlock9Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart1Item0 (case7BoolAndTrue case7SourceBlock9KeysPart1Item1 (case7BoolAndTrue case7SourceBlock9KeysPart1Item2 (case7BoolAndTrue case7SourceBlock9KeysPart1Item3 rfl))))

private theorem case7SourceBlock9RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry68.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry70.2))) && (((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry82.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry88.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock9RowsPart2Item0 : case7RowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock9KeysPart2Item0 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock9RowsPart2Item1 : case7RowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock9KeysPart2Item1 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock9RowsPart2Item2 : case7RowOk ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock9KeysPart2Item2 : decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock9RowsPart2Item3 : case7RowOk ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock9KeysPart2Item3 : decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock9RowsPart2 : case7RowsForBlock9Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part2, List.all_cons, List.all_nil, case7SourceBlock9RowsPart2Item0, case7SourceBlock9RowsPart2Item1, case7SourceBlock9RowsPart2Item2, case7SourceBlock9RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart2 :
    case7RowsForBlock9Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart2Item0 (case7BoolAndTrue case7SourceBlock9KeysPart2Item1 (case7BoolAndTrue case7SourceBlock9KeysPart2Item2 (case7BoolAndTrue case7SourceBlock9KeysPart2Item3 rfl))))

theorem case7SourceBlock9RowsPart3Item0 : case7RowOk ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock9KeysPart3Item0 : decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock9RowsPart3Item1 : case7RowOk ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock9KeysPart3Item1 : decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry82 case7BEntryMem82 (by decide))

theorem case7SourceBlock9RowsPart3Item2 : case7RowOk ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock9KeysPart3Item2 : decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry88 case7BEntryMem88 (by decide))

theorem case7SourceBlock9RowsPart3Item3 : case7RowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock9KeysPart3Item3 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock9RowsPart3 : case7RowsForBlock9Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part3, List.all_cons, List.all_nil, case7SourceBlock9RowsPart3Item0, case7SourceBlock9RowsPart3Item1, case7SourceBlock9RowsPart3Item2, case7SourceBlock9RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart3 :
    case7RowsForBlock9Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart3Item0 (case7BoolAndTrue case7SourceBlock9KeysPart3Item1 (case7BoolAndTrue case7SourceBlock9KeysPart3Item2 (case7BoolAndTrue case7SourceBlock9KeysPart3Item3 rfl))))

private theorem case7SourceBlock9RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry74.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry76.2))) && (((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry83.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry89.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry78.2)))) = true := by decide +kernel

theorem case7SourceBlock9RowsPart4Item0 : case7RowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock9KeysPart4Item0 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock9RowsPart4Item1 : case7RowOk ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock9KeysPart4Item1 : decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock9RowsPart4Item2 : case7RowOk ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock9KeysPart4Item2 : decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock9RowsPart4Item3 : case7RowOk ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock9KeysPart4Item3 : decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock9RowsPart4 : case7RowsForBlock9Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part4, List.all_cons, List.all_nil, case7SourceBlock9RowsPart4Item0, case7SourceBlock9RowsPart4Item1, case7SourceBlock9RowsPart4Item2, case7SourceBlock9RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart4 :
    case7RowsForBlock9Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart4Item0 (case7BoolAndTrue case7SourceBlock9KeysPart4Item1 (case7BoolAndTrue case7SourceBlock9KeysPart4Item2 (case7BoolAndTrue case7SourceBlock9KeysPart4Item3 rfl))))

theorem case7SourceBlock9RowsPart5Item0 : case7RowOk ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock9KeysPart5Item0 : decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry83 case7BEntryMem83 (by decide))

theorem case7SourceBlock9RowsPart5Item1 : case7RowOk ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock9KeysPart5Item1 : decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry89 case7BEntryMem89 (by decide))

theorem case7SourceBlock9RowsPart5Item2 : case7RowOk ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock9KeysPart5Item2 : decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock9RowsPart5Item3 : case7RowOk ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock9KeysPart5Item3 : decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock9RowsPart5 : case7RowsForBlock9Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part5, List.all_cons, List.all_nil, case7SourceBlock9RowsPart5Item0, case7SourceBlock9RowsPart5Item1, case7SourceBlock9RowsPart5Item2, case7SourceBlock9RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart5 :
    case7RowsForBlock9Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart5Item0 (case7BoolAndTrue case7SourceBlock9KeysPart5Item1 (case7BoolAndTrue case7SourceBlock9KeysPart5Item2 (case7BoolAndTrue case7SourceBlock9KeysPart5Item3 rfl))))

private theorem case7SourceBlock9RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry84.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry90.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry80.2))) && (((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry85.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry91.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry92.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry86.2)))) = true := by decide +kernel

theorem case7SourceBlock9RowsPart6Item0 : case7RowOk ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock9KeysPart6Item0 : decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock9RowsPart6Item1 : case7RowOk ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock9KeysPart6Item1 : decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry84 case7BEntryMem84 (by decide))

theorem case7SourceBlock9RowsPart6Item2 : case7RowOk ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock9KeysPart6Item2 : decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry90 case7BEntryMem90 (by decide))

theorem case7SourceBlock9RowsPart6Item3 : case7RowOk ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock9KeysPart6Item3 : decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock9RowsPart6 : case7RowsForBlock9Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part6, List.all_cons, List.all_nil, case7SourceBlock9RowsPart6Item0, case7SourceBlock9RowsPart6Item1, case7SourceBlock9RowsPart6Item2, case7SourceBlock9RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart6 :
    case7RowsForBlock9Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart6Item0 (case7BoolAndTrue case7SourceBlock9KeysPart6Item1 (case7BoolAndTrue case7SourceBlock9KeysPart6Item2 (case7BoolAndTrue case7SourceBlock9KeysPart6Item3 rfl))))

theorem case7SourceBlock9RowsPart7Item0 : case7RowOk ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock9KeysPart7Item0 : decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry85 case7BEntryMem85 (by decide))

theorem case7SourceBlock9RowsPart7Item1 : case7RowOk ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock9KeysPart7Item1 : decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry91 case7BEntryMem91 (by decide))

theorem case7SourceBlock9RowsPart7Item2 : case7RowOk ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock9KeysPart7Item2 : decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry92 case7BEntryMem92 (by decide))

theorem case7SourceBlock9RowsPart7Item3 : case7RowOk ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock9KeysPart7Item3 : decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock9RowsPart7 : case7RowsForBlock9Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part7, List.all_cons, List.all_nil, case7SourceBlock9RowsPart7Item0, case7SourceBlock9RowsPart7Item1, case7SourceBlock9RowsPart7Item2, case7SourceBlock9RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart7 :
    case7RowsForBlock9Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart7Item0 (case7BoolAndTrue case7SourceBlock9KeysPart7Item1 (case7BoolAndTrue case7SourceBlock9KeysPart7Item2 (case7BoolAndTrue case7SourceBlock9KeysPart7Item3 rfl))))

private theorem case7SourceBlock9RowsPart8Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry93.2) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry103.2))) && (((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry95.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry105.2)) && ((sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry81.2) && (sparseRow (case7LookupBlock case7BlockCache 9) case7BEntry87.2)))) = true := by decide +kernel

theorem case7SourceBlock9RowsPart8Item0 : case7RowOk ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart8Item0_batch).1).1)
theorem case7SourceBlock9KeysPart8Item0 : decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock9RowsPart8Item1 : case7RowOk ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock9KeysPart8Item1 : decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock9RowsPart8Item2 : case7RowOk ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock9KeysPart8Item2 : decide (((9,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock9RowsPart8Item3 : case7RowOk ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock9KeysPart8Item3 : decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock9RowsPart8 : case7RowsForBlock9Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part8, List.all_cons, List.all_nil, case7SourceBlock9RowsPart8Item0, case7SourceBlock9RowsPart8Item1, case7SourceBlock9RowsPart8Item2, case7SourceBlock9RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock9KeysPart8 :
    case7RowsForBlock9Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart8Item0 (case7BoolAndTrue case7SourceBlock9KeysPart8Item1 (case7BoolAndTrue case7SourceBlock9KeysPart8Item2 (case7BoolAndTrue case7SourceBlock9KeysPart8Item3 rfl))))

theorem case7SourceBlock9RowsPart9Item0 : case7RowOk ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock9KeysPart9Item0 : decide (((9,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock9RowsPart9Item1 : case7RowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock9KeysPart9Item1 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock9RowsPart9Item2 : case7RowOk ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock9RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock9KeysPart9Item2 : decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry87 case7BEntryMem87 (by decide))

theorem case7SourceBlock9RowsPart9 : case7RowsForBlock9Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock9Part9, List.all_cons, List.all_nil, case7SourceBlock9RowsPart9Item0, case7SourceBlock9RowsPart9Item1, case7SourceBlock9RowsPart9Item2, Bool.true_and]

theorem case7SourceBlock9KeysPart9 :
    case7RowsForBlock9Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock9KeysPart9Item0 (case7BoolAndTrue case7SourceBlock9KeysPart9Item1 (case7BoolAndTrue case7SourceBlock9KeysPart9Item2 rfl)))

theorem case7SourceBlock9Rows :
    case7RangeCheck case7ActualBlockRowsOK 9 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock9.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock9RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock9RowsPart0 p hp

theorem case7SourceBlock9Keys :
    case7RangeCheck case7ActualBlockKeysOK 9 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock9KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock9KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
