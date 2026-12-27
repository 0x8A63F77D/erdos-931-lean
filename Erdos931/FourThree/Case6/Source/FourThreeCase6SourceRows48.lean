module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock48Enum :
    case6RangeCheck case6RowBlockCheck 48 1 = true :=
  case6BoundedRows_check 48 (by decide +kernel)

theorem case6SourceBlock48RowsPart0 : case6RowsForBlock48Part0.all case6RowOk = true := by simp [case6RowsForBlock48Part0]
theorem case6SourceBlock48KeysPart0 :
    case6RowsForBlock48Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock48Part0]

theorem case6SourceBlock48Rows :
    case6RangeCheck case6ActualBlockRowsOK 48 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock48.all case6RowOk) = true
  exact case6SourceBlock48RowsPart0

theorem case6SourceBlock48Keys :
    case6RangeCheck case6ActualBlockKeysOK 48 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock48.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock48KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock49Enum :
    case6RangeCheck case6RowBlockCheck 49 1 = true :=
  case6BoundedRows_check 49 (by decide +kernel)

private theorem case6SourceBlock49RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 49) case6BEntry59.2) = true := by decide +kernel

theorem case6SourceBlock49RowsPart0Item0 : case6RowOk ((49,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((49,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero case6SourceBlock49RowsPart0Item0_batch)
theorem case6SourceBlock49KeysPart0Item0 : decide (((49,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((49,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock49RowsPart0 : case6RowsForBlock49Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock49Part0, List.all_cons, List.all_nil, case6SourceBlock49RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock49KeysPart0 :
    case6RowsForBlock49Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((49,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock49KeysPart0Item0 rfl)

theorem case6SourceBlock49Rows :
    case6RangeCheck case6ActualBlockRowsOK 49 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock49.all case6RowOk) = true
  exact case6SourceBlock49RowsPart0

theorem case6SourceBlock49Keys :
    case6RangeCheck case6ActualBlockKeysOK 49 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock49.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock49KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock50Enum :
    case6RangeCheck case6RowBlockCheck 50 1 = true :=
  case6BoundedRows_check 50 (by decide +kernel)

private theorem case6SourceBlock50RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry124.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry125.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart0Item0 : case6RowOk ((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart0Item0 : decide (((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock50RowsPart0Item1 : case6RowOk ((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart0Item1 : decide (((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock50RowsPart0Item2 : case6RowOk ((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart0Item2 : decide (((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock50RowsPart0Item3 : case6RowOk ((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart0Item3 : decide (((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock50RowsPart0 : case6RowsForBlock50Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part0, List.all_cons, List.all_nil, case6SourceBlock50RowsPart0Item0, case6SourceBlock50RowsPart0Item1, case6SourceBlock50RowsPart0Item2, case6SourceBlock50RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart0 :
    case6RowsForBlock50Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart0Item0 (case6BoolAndTrue case6SourceBlock50KeysPart0Item1 (case6BoolAndTrue case6SourceBlock50KeysPart0Item2 (case6BoolAndTrue case6SourceBlock50KeysPart0Item3 rfl))))

theorem case6SourceBlock50RowsPart1Item0 : case6RowOk ((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart1Item0 : decide (((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock50RowsPart1Item1 : case6RowOk ((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart1Item1 : decide (((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock50RowsPart1Item2 : case6RowOk ((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart1Item2 : decide (((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock50RowsPart1Item3 : case6RowOk ((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart1Item3 : decide (((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock50RowsPart1 : case6RowsForBlock50Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part1, List.all_cons, List.all_nil, case6SourceBlock50RowsPart1Item0, case6SourceBlock50RowsPart1Item1, case6SourceBlock50RowsPart1Item2, case6SourceBlock50RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart1 :
    case6RowsForBlock50Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart1Item0 (case6BoolAndTrue case6SourceBlock50KeysPart1Item1 (case6BoolAndTrue case6SourceBlock50KeysPart1Item2 (case6BoolAndTrue case6SourceBlock50KeysPart1Item3 rfl))))

private theorem case6SourceBlock50RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry126.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry127.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry129.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry130.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry131.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry132.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry133.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart2Item0 : case6RowOk ((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart2Item0 : decide (((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry126 case6BEntryMem126 (by decide))

theorem case6SourceBlock50RowsPart2Item1 : case6RowOk ((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry127 case6BEntryMem127
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart2Item1 : decide (((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry127 case6BEntryMem127 (by decide))

theorem case6SourceBlock50RowsPart2Item2 : case6RowOk ((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart2Item2 : decide (((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock50RowsPart2Item3 : case6RowOk ((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart2Item3 : decide (((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock50RowsPart2 : case6RowsForBlock50Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part2, List.all_cons, List.all_nil, case6SourceBlock50RowsPart2Item0, case6SourceBlock50RowsPart2Item1, case6SourceBlock50RowsPart2Item2, case6SourceBlock50RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart2 :
    case6RowsForBlock50Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart2Item0 (case6BoolAndTrue case6SourceBlock50KeysPart2Item1 (case6BoolAndTrue case6SourceBlock50KeysPart2Item2 (case6BoolAndTrue case6SourceBlock50KeysPart2Item3 rfl))))

theorem case6SourceBlock50RowsPart3Item0 : case6RowOk ((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart3Item0 : decide (((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock50RowsPart3Item1 : case6RowOk ((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart3Item1 : decide (((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock50RowsPart3Item2 : case6RowOk ((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart3Item2 : decide (((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock50RowsPart3Item3 : case6RowOk ((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart3Item3 : decide (((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock50RowsPart3 : case6RowsForBlock50Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part3, List.all_cons, List.all_nil, case6SourceBlock50RowsPart3Item0, case6SourceBlock50RowsPart3Item1, case6SourceBlock50RowsPart3Item2, case6SourceBlock50RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart3 :
    case6RowsForBlock50Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart3Item0 (case6BoolAndTrue case6SourceBlock50KeysPart3Item1 (case6BoolAndTrue case6SourceBlock50KeysPart3Item2 (case6BoolAndTrue case6SourceBlock50KeysPart3Item3 rfl))))

private theorem case6SourceBlock50RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry134.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry135.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry137.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry138.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry139.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry140.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry141.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart4Item0 : case6RowOk ((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart4Item0 : decide (((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry134 case6BEntryMem134 (by decide))

theorem case6SourceBlock50RowsPart4Item1 : case6RowOk ((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry135 case6BEntryMem135
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart4Item1 : decide (((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry135 case6BEntryMem135 (by decide))

theorem case6SourceBlock50RowsPart4Item2 : case6RowOk ((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart4Item2 : decide (((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock50RowsPart4Item3 : case6RowOk ((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart4Item3 : decide (((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock50RowsPart4 : case6RowsForBlock50Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part4, List.all_cons, List.all_nil, case6SourceBlock50RowsPart4Item0, case6SourceBlock50RowsPart4Item1, case6SourceBlock50RowsPart4Item2, case6SourceBlock50RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart4 :
    case6RowsForBlock50Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart4Item0 (case6BoolAndTrue case6SourceBlock50KeysPart4Item1 (case6BoolAndTrue case6SourceBlock50KeysPart4Item2 (case6BoolAndTrue case6SourceBlock50KeysPart4Item3 rfl))))

theorem case6SourceBlock50RowsPart5Item0 : case6RowOk ((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart5Item0 : decide (((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock50RowsPart5Item1 : case6RowOk ((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart5Item1 : decide (((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock50RowsPart5Item2 : case6RowOk ((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart5Item2 : decide (((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry140 case6BEntryMem140 (by decide))

theorem case6SourceBlock50RowsPart5Item3 : case6RowOk ((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry141 case6BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart5Item3 : decide (((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry141 case6BEntryMem141 (by decide))

theorem case6SourceBlock50RowsPart5 : case6RowsForBlock50Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part5, List.all_cons, List.all_nil, case6SourceBlock50RowsPart5Item0, case6SourceBlock50RowsPart5Item1, case6SourceBlock50RowsPart5Item2, case6SourceBlock50RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart5 :
    case6RowsForBlock50Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart5Item0 (case6BoolAndTrue case6SourceBlock50KeysPart5Item1 (case6BoolAndTrue case6SourceBlock50KeysPart5Item2 (case6BoolAndTrue case6SourceBlock50KeysPart5Item3 rfl))))

private theorem case6SourceBlock50RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry142.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry143.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry144.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry145.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry146.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry147.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry148.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry149.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart6Item0 : case6RowOk ((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart6Item0 : decide (((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock50RowsPart6Item1 : case6RowOk ((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart6Item1 : decide (((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock50RowsPart6Item2 : case6RowOk ((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart6Item2 : decide (((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry144 case6BEntryMem144 (by decide))

theorem case6SourceBlock50RowsPart6Item3 : case6RowOk ((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry145 case6BEntryMem145
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart6Item3 : decide (((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry145 case6BEntryMem145 (by decide))

theorem case6SourceBlock50RowsPart6 : case6RowsForBlock50Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part6, List.all_cons, List.all_nil, case6SourceBlock50RowsPart6Item0, case6SourceBlock50RowsPart6Item1, case6SourceBlock50RowsPart6Item2, case6SourceBlock50RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart6 :
    case6RowsForBlock50Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart6Item0 (case6BoolAndTrue case6SourceBlock50KeysPart6Item1 (case6BoolAndTrue case6SourceBlock50KeysPart6Item2 (case6BoolAndTrue case6SourceBlock50KeysPart6Item3 rfl))))

theorem case6SourceBlock50RowsPart7Item0 : case6RowOk ((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart7Item0 : decide (((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry146 case6BEntryMem146 (by decide))

theorem case6SourceBlock50RowsPart7Item1 : case6RowOk ((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry147 case6BEntryMem147
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart7Item1 : decide (((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry147 case6BEntryMem147 (by decide))

theorem case6SourceBlock50RowsPart7Item2 : case6RowOk ((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart7Item2 : decide (((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock50RowsPart7Item3 : case6RowOk ((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart7Item3 : decide (((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock50RowsPart7 : case6RowsForBlock50Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part7, List.all_cons, List.all_nil, case6SourceBlock50RowsPart7Item0, case6SourceBlock50RowsPart7Item1, case6SourceBlock50RowsPart7Item2, case6SourceBlock50RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart7 :
    case6RowsForBlock50Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart7Item0 (case6BoolAndTrue case6SourceBlock50KeysPart7Item1 (case6BoolAndTrue case6SourceBlock50KeysPart7Item2 (case6BoolAndTrue case6SourceBlock50KeysPart7Item3 rfl))))

private theorem case6SourceBlock50RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry150.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry151.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry152.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry153.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry154.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry155.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry156.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry157.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart8Item0 : case6RowOk ((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart8Item0 : decide (((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock50RowsPart8Item1 : case6RowOk ((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart8Item1 : decide (((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151 (by decide))

theorem case6SourceBlock50RowsPart8Item2 : case6RowOk ((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart8Item2 : decide (((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152 (by decide))

theorem case6SourceBlock50RowsPart8Item3 : case6RowOk ((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart8Item3 : decide (((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry153 case6BEntryMem153 (by decide))

theorem case6SourceBlock50RowsPart8 : case6RowsForBlock50Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part8, List.all_cons, List.all_nil, case6SourceBlock50RowsPart8Item0, case6SourceBlock50RowsPart8Item1, case6SourceBlock50RowsPart8Item2, case6SourceBlock50RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart8 :
    case6RowsForBlock50Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart8Item0 (case6BoolAndTrue case6SourceBlock50KeysPart8Item1 (case6BoolAndTrue case6SourceBlock50KeysPart8Item2 (case6BoolAndTrue case6SourceBlock50KeysPart8Item3 rfl))))

theorem case6SourceBlock50RowsPart9Item0 : case6RowOk ((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry154 case6BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart9Item0 : decide (((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry154 case6BEntryMem154 (by decide))

theorem case6SourceBlock50RowsPart9Item1 : case6RowOk ((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart9Item1 : decide (((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock50RowsPart9Item2 : case6RowOk ((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart9Item2 : decide (((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156 (by decide))

theorem case6SourceBlock50RowsPart9Item3 : case6RowOk ((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart9Item3 : decide (((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157 (by decide))

theorem case6SourceBlock50RowsPart9 : case6RowsForBlock50Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part9, List.all_cons, List.all_nil, case6SourceBlock50RowsPart9Item0, case6SourceBlock50RowsPart9Item1, case6SourceBlock50RowsPart9Item2, case6SourceBlock50RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart9 :
    case6RowsForBlock50Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart9Item0 (case6BoolAndTrue case6SourceBlock50KeysPart9Item1 (case6BoolAndTrue case6SourceBlock50KeysPart9Item2 (case6BoolAndTrue case6SourceBlock50KeysPart9Item3 rfl))))

private theorem case6SourceBlock50RowsPart10Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry158.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry159.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry160.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry161.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry162.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry163.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry164.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry165.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart10Item0 : case6RowOk ((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart10Item0 : decide (((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry158 case6BEntryMem158 (by decide))

theorem case6SourceBlock50RowsPart10Item1 : case6RowOk ((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry159 case6BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart10Item1 : decide (((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry159 case6BEntryMem159 (by decide))

theorem case6SourceBlock50RowsPart10Item2 : case6RowOk ((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart10Item2 : decide (((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160 (by decide))

theorem case6SourceBlock50RowsPart10Item3 : case6RowOk ((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart10Item3 : decide (((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry161 case6BEntryMem161 (by decide))

theorem case6SourceBlock50RowsPart10 : case6RowsForBlock50Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part10, List.all_cons, List.all_nil, case6SourceBlock50RowsPart10Item0, case6SourceBlock50RowsPart10Item1, case6SourceBlock50RowsPart10Item2, case6SourceBlock50RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart10 :
    case6RowsForBlock50Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart10Item0 (case6BoolAndTrue case6SourceBlock50KeysPart10Item1 (case6BoolAndTrue case6SourceBlock50KeysPart10Item2 (case6BoolAndTrue case6SourceBlock50KeysPart10Item3 rfl))))

theorem case6SourceBlock50RowsPart11Item0 : case6RowOk ((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry162 case6BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart11Item0 : decide (((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry162 case6BEntryMem162 (by decide))

theorem case6SourceBlock50RowsPart11Item1 : case6RowOk ((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry163 case6BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart11Item1 : decide (((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry163 case6BEntryMem163 (by decide))

theorem case6SourceBlock50RowsPart11Item2 : case6RowOk ((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart11Item2 : decide (((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164 (by decide))

theorem case6SourceBlock50RowsPart11Item3 : case6RowOk ((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart11Item3 : decide (((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165 (by decide))

theorem case6SourceBlock50RowsPart11 : case6RowsForBlock50Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part11, List.all_cons, List.all_nil, case6SourceBlock50RowsPart11Item0, case6SourceBlock50RowsPart11Item1, case6SourceBlock50RowsPart11Item2, case6SourceBlock50RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart11 :
    case6RowsForBlock50Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart11Item0 (case6BoolAndTrue case6SourceBlock50KeysPart11Item1 (case6BoolAndTrue case6SourceBlock50KeysPart11Item2 (case6BoolAndTrue case6SourceBlock50KeysPart11Item3 rfl))))

private theorem case6SourceBlock50RowsPart12Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry166.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry167.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry168.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry169.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry170.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry171.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry172.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry173.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart12Item0 : case6RowOk ((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart12Item0 : decide (((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry166 case6BEntryMem166 (by decide))

theorem case6SourceBlock50RowsPart12Item1 : case6RowOk ((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry167 case6BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart12Item1 : decide (((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry167 case6BEntryMem167 (by decide))

theorem case6SourceBlock50RowsPart12Item2 : case6RowOk ((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart12Item2 : decide (((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry168 case6BEntryMem168 (by decide))

theorem case6SourceBlock50RowsPart12Item3 : case6RowOk ((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry169 case6BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart12Item3 : decide (((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry169 case6BEntryMem169 (by decide))

theorem case6SourceBlock50RowsPart12 : case6RowsForBlock50Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part12, List.all_cons, List.all_nil, case6SourceBlock50RowsPart12Item0, case6SourceBlock50RowsPart12Item1, case6SourceBlock50RowsPart12Item2, case6SourceBlock50RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart12 :
    case6RowsForBlock50Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart12Item0 (case6BoolAndTrue case6SourceBlock50KeysPart12Item1 (case6BoolAndTrue case6SourceBlock50KeysPart12Item2 (case6BoolAndTrue case6SourceBlock50KeysPart12Item3 rfl))))

theorem case6SourceBlock50RowsPart13Item0 : case6RowOk ((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry170 case6BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart13Item0 : decide (((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry170 case6BEntryMem170 (by decide))

theorem case6SourceBlock50RowsPart13Item1 : case6RowOk ((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart13Item1 : decide (((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171 (by decide))

theorem case6SourceBlock50RowsPart13Item2 : case6RowOk ((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart13Item2 : decide (((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172 (by decide))

theorem case6SourceBlock50RowsPart13Item3 : case6RowOk ((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry173 case6BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart12Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart13Item3 : decide (((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry173 case6BEntryMem173 (by decide))

theorem case6SourceBlock50RowsPart13 : case6RowsForBlock50Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part13, List.all_cons, List.all_nil, case6SourceBlock50RowsPart13Item0, case6SourceBlock50RowsPart13Item1, case6SourceBlock50RowsPart13Item2, case6SourceBlock50RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart13 :
    case6RowsForBlock50Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart13Item0 (case6BoolAndTrue case6SourceBlock50KeysPart13Item1 (case6BoolAndTrue case6SourceBlock50KeysPart13Item2 (case6BoolAndTrue case6SourceBlock50KeysPart13Item3 rfl))))

private theorem case6SourceBlock50RowsPart14Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry174.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry175.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry176.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry177.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry179.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry180.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry181.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart14Item0 : case6RowOk ((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry174 case6BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).1).1).1)
theorem case6SourceBlock50KeysPart14Item0 : decide (((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry174 case6BEntryMem174 (by decide))

theorem case6SourceBlock50RowsPart14Item1 : case6RowOk ((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry175 case6BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).1).1).2)
theorem case6SourceBlock50KeysPart14Item1 : decide (((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry175 case6BEntryMem175 (by decide))

theorem case6SourceBlock50RowsPart14Item2 : case6RowOk ((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry176 case6BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart14Item2 : decide (((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry176 case6BEntryMem176 (by decide))

theorem case6SourceBlock50RowsPart14Item3 : case6RowOk ((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart14Item3 : decide (((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock50RowsPart14 : case6RowsForBlock50Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part14, List.all_cons, List.all_nil, case6SourceBlock50RowsPart14Item0, case6SourceBlock50RowsPart14Item1, case6SourceBlock50RowsPart14Item2, case6SourceBlock50RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart14 :
    case6RowsForBlock50Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart14Item0 (case6BoolAndTrue case6SourceBlock50KeysPart14Item1 (case6BoolAndTrue case6SourceBlock50KeysPart14Item2 (case6BoolAndTrue case6SourceBlock50KeysPart14Item3 rfl))))

theorem case6SourceBlock50RowsPart15Item0 : case6RowOk ((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart15Item0 : decide (((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock50RowsPart15Item1 : case6RowOk ((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart15Item1 : decide (((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock50RowsPart15Item2 : case6RowOk ((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart15Item2 : decide (((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock50RowsPart15Item3 : case6RowOk ((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart14Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart15Item3 : decide (((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock50RowsPart15 : case6RowsForBlock50Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part15, List.all_cons, List.all_nil, case6SourceBlock50RowsPart15Item0, case6SourceBlock50RowsPart15Item1, case6SourceBlock50RowsPart15Item2, case6SourceBlock50RowsPart15Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart15 :
    case6RowsForBlock50Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart15Item0 (case6BoolAndTrue case6SourceBlock50KeysPart15Item1 (case6BoolAndTrue case6SourceBlock50KeysPart15Item2 (case6BoolAndTrue case6SourceBlock50KeysPart15Item3 rfl))))

private theorem case6SourceBlock50RowsPart16Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry182.2) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry184.2))) && (((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry186.2)) && ((sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 50) case6BEntry188.2)))) = true := by decide +kernel

theorem case6SourceBlock50RowsPart16Item0 : case6RowOk ((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart16Item0_batch).1).1)
theorem case6SourceBlock50KeysPart16Item0 : decide (((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock50RowsPart16Item1 : case6RowOk ((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart16Item0_batch).1).2).1)
theorem case6SourceBlock50KeysPart16Item1 : decide (((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock50RowsPart16Item2 : case6RowOk ((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart16Item0_batch).1).2).2)
theorem case6SourceBlock50KeysPart16Item2 : decide (((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock50RowsPart16Item3 : case6RowOk ((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart16Item0_batch).2).1).1)
theorem case6SourceBlock50KeysPart16Item3 : decide (((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock50RowsPart16 : case6RowsForBlock50Part16.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part16, List.all_cons, List.all_nil, case6SourceBlock50RowsPart16Item0, case6SourceBlock50RowsPart16Item1, case6SourceBlock50RowsPart16Item2, case6SourceBlock50RowsPart16Item3, Bool.true_and]

theorem case6SourceBlock50KeysPart16 :
    case6RowsForBlock50Part16.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart16Item0 (case6BoolAndTrue case6SourceBlock50KeysPart16Item1 (case6BoolAndTrue case6SourceBlock50KeysPart16Item2 (case6BoolAndTrue case6SourceBlock50KeysPart16Item3 rfl))))

theorem case6SourceBlock50RowsPart17Item0 : case6RowOk ((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart16Item0_batch).2).1).2)
theorem case6SourceBlock50KeysPart17Item0 : decide (((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock50RowsPart17Item1 : case6RowOk ((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart16Item0_batch).2).2).1)
theorem case6SourceBlock50KeysPart17Item1 : decide (((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock50RowsPart17Item2 : case6RowOk ((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock50RowsPart16Item0_batch).2).2).2)
theorem case6SourceBlock50KeysPart17Item2 : decide (((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock50RowsPart17 : case6RowsForBlock50Part17.all case6RowOk = true := by
  simp only [case6RowsForBlock50Part17, List.all_cons, List.all_nil, case6SourceBlock50RowsPart17Item0, case6SourceBlock50RowsPart17Item1, case6SourceBlock50RowsPart17Item2, Bool.true_and]

theorem case6SourceBlock50KeysPart17 :
    case6RowsForBlock50Part17.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((50,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock50KeysPart17Item0 (case6BoolAndTrue case6SourceBlock50KeysPart17Item1 (case6BoolAndTrue case6SourceBlock50KeysPart17Item2 rfl)))

theorem case6SourceBlock50Rows :
    case6RangeCheck case6ActualBlockRowsOK 50 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock50.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock50 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock50RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock50RowsPart0 p hp

theorem case6SourceBlock50Keys :
    case6RangeCheck case6ActualBlockKeysOK 50 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock50.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock50 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock50KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock50KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock51Enum :
    case6RangeCheck case6RowBlockCheck 51 1 = true :=
  case6BoundedRows_check 51 (by decide +kernel)

private theorem case6SourceBlock51RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry124.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry125.2)))) = true := by decide +kernel

theorem case6SourceBlock51RowsPart0Item0 : case6RowOk ((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock51KeysPart0Item0 : decide (((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock51RowsPart0Item1 : case6RowOk ((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock51KeysPart0Item1 : decide (((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock51RowsPart0Item2 : case6RowOk ((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock51KeysPart0Item2 : decide (((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock51RowsPart0Item3 : case6RowOk ((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock51KeysPart0Item3 : decide (((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock51RowsPart0 : case6RowsForBlock51Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part0, List.all_cons, List.all_nil, case6SourceBlock51RowsPart0Item0, case6SourceBlock51RowsPart0Item1, case6SourceBlock51RowsPart0Item2, case6SourceBlock51RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart0 :
    case6RowsForBlock51Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart0Item0 (case6BoolAndTrue case6SourceBlock51KeysPart0Item1 (case6BoolAndTrue case6SourceBlock51KeysPart0Item2 (case6BoolAndTrue case6SourceBlock51KeysPart0Item3 rfl))))

theorem case6SourceBlock51RowsPart1Item0 : case6RowOk ((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock51KeysPart1Item0 : decide (((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock51RowsPart1Item1 : case6RowOk ((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock51KeysPart1Item1 : decide (((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock51RowsPart1Item2 : case6RowOk ((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock51KeysPart1Item2 : decide (((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock51RowsPart1Item3 : case6RowOk ((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock51KeysPart1Item3 : decide (((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock51RowsPart1 : case6RowsForBlock51Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part1, List.all_cons, List.all_nil, case6SourceBlock51RowsPart1Item0, case6SourceBlock51RowsPart1Item1, case6SourceBlock51RowsPart1Item2, case6SourceBlock51RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart1 :
    case6RowsForBlock51Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart1Item0 (case6BoolAndTrue case6SourceBlock51KeysPart1Item1 (case6BoolAndTrue case6SourceBlock51KeysPart1Item2 (case6BoolAndTrue case6SourceBlock51KeysPart1Item3 rfl))))

private theorem case6SourceBlock51RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry129.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry130.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry131.2))) && (((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry132.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry133.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry137.2)))) = true := by decide +kernel

theorem case6SourceBlock51RowsPart2Item0 : case6RowOk ((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock51KeysPart2Item0 : decide (((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock51RowsPart2Item1 : case6RowOk ((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock51KeysPart2Item1 : decide (((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock51RowsPart2Item2 : case6RowOk ((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock51KeysPart2Item2 : decide (((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock51RowsPart2Item3 : case6RowOk ((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock51KeysPart2Item3 : decide (((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock51RowsPart2 : case6RowsForBlock51Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part2, List.all_cons, List.all_nil, case6SourceBlock51RowsPart2Item0, case6SourceBlock51RowsPart2Item1, case6SourceBlock51RowsPart2Item2, case6SourceBlock51RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart2 :
    case6RowsForBlock51Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart2Item0 (case6BoolAndTrue case6SourceBlock51KeysPart2Item1 (case6BoolAndTrue case6SourceBlock51KeysPart2Item2 (case6BoolAndTrue case6SourceBlock51KeysPart2Item3 rfl))))

theorem case6SourceBlock51RowsPart3Item0 : case6RowOk ((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock51KeysPart3Item0 : decide (((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock51RowsPart3Item1 : case6RowOk ((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock51KeysPart3Item1 : decide (((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock51RowsPart3Item2 : case6RowOk ((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock51KeysPart3Item2 : decide (((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock51RowsPart3Item3 : case6RowOk ((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock51KeysPart3Item3 : decide (((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock51RowsPart3 : case6RowsForBlock51Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part3, List.all_cons, List.all_nil, case6SourceBlock51RowsPart3Item0, case6SourceBlock51RowsPart3Item1, case6SourceBlock51RowsPart3Item2, case6SourceBlock51RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart3 :
    case6RowsForBlock51Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart3Item0 (case6BoolAndTrue case6SourceBlock51KeysPart3Item1 (case6BoolAndTrue case6SourceBlock51KeysPart3Item2 (case6BoolAndTrue case6SourceBlock51KeysPart3Item3 rfl))))

private theorem case6SourceBlock51RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry138.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry139.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry142.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry143.2))) && (((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry148.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry149.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry150.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry155.2)))) = true := by decide +kernel

theorem case6SourceBlock51RowsPart4Item0 : case6RowOk ((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock51KeysPart4Item0 : decide (((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock51RowsPart4Item1 : case6RowOk ((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock51KeysPart4Item1 : decide (((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock51RowsPart4Item2 : case6RowOk ((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock51KeysPart4Item2 : decide (((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock51RowsPart4Item3 : case6RowOk ((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock51KeysPart4Item3 : decide (((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock51RowsPart4 : case6RowsForBlock51Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part4, List.all_cons, List.all_nil, case6SourceBlock51RowsPart4Item0, case6SourceBlock51RowsPart4Item1, case6SourceBlock51RowsPart4Item2, case6SourceBlock51RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart4 :
    case6RowsForBlock51Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart4Item0 (case6BoolAndTrue case6SourceBlock51KeysPart4Item1 (case6BoolAndTrue case6SourceBlock51KeysPart4Item2 (case6BoolAndTrue case6SourceBlock51KeysPart4Item3 rfl))))

theorem case6SourceBlock51RowsPart5Item0 : case6RowOk ((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock51KeysPart5Item0 : decide (((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock51RowsPart5Item1 : case6RowOk ((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock51KeysPart5Item1 : decide (((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock51RowsPart5Item2 : case6RowOk ((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock51KeysPart5Item2 : decide (((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock51RowsPart5Item3 : case6RowOk ((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock51KeysPart5Item3 : decide (((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock51RowsPart5 : case6RowsForBlock51Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part5, List.all_cons, List.all_nil, case6SourceBlock51RowsPart5Item0, case6SourceBlock51RowsPart5Item1, case6SourceBlock51RowsPart5Item2, case6SourceBlock51RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart5 :
    case6RowsForBlock51Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart5Item0 (case6BoolAndTrue case6SourceBlock51KeysPart5Item1 (case6BoolAndTrue case6SourceBlock51KeysPart5Item2 (case6BoolAndTrue case6SourceBlock51KeysPart5Item3 rfl))))

private theorem case6SourceBlock51RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry171.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry172.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry178.2))) && (((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry182.2)))) = true := by decide +kernel

theorem case6SourceBlock51RowsPart6Item0 : case6RowOk ((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock51KeysPart6Item0 : decide (((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry171 case6BEntryMem171 (by decide))

theorem case6SourceBlock51RowsPart6Item1 : case6RowOk ((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock51KeysPart6Item1 : decide (((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry172 case6BEntryMem172 (by decide))

theorem case6SourceBlock51RowsPart6Item2 : case6RowOk ((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock51KeysPart6Item2 : decide (((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock51RowsPart6Item3 : case6RowOk ((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock51KeysPart6Item3 : decide (((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock51RowsPart6 : case6RowsForBlock51Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part6, List.all_cons, List.all_nil, case6SourceBlock51RowsPart6Item0, case6SourceBlock51RowsPart6Item1, case6SourceBlock51RowsPart6Item2, case6SourceBlock51RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart6 :
    case6RowsForBlock51Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart6Item0 (case6BoolAndTrue case6SourceBlock51KeysPart6Item1 (case6BoolAndTrue case6SourceBlock51KeysPart6Item2 (case6BoolAndTrue case6SourceBlock51KeysPart6Item3 rfl))))

theorem case6SourceBlock51RowsPart7Item0 : case6RowOk ((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock51KeysPart7Item0 : decide (((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock51RowsPart7Item1 : case6RowOk ((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock51KeysPart7Item1 : decide (((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock51RowsPart7Item2 : case6RowOk ((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock51KeysPart7Item2 : decide (((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock51RowsPart7Item3 : case6RowOk ((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock51KeysPart7Item3 : decide (((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock51RowsPart7 : case6RowsForBlock51Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part7, List.all_cons, List.all_nil, case6SourceBlock51RowsPart7Item0, case6SourceBlock51RowsPart7Item1, case6SourceBlock51RowsPart7Item2, case6SourceBlock51RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart7 :
    case6RowsForBlock51Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart7Item0 (case6BoolAndTrue case6SourceBlock51KeysPart7Item1 (case6BoolAndTrue case6SourceBlock51KeysPart7Item2 (case6BoolAndTrue case6SourceBlock51KeysPart7Item3 rfl))))

private theorem case6SourceBlock51RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry183.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry185.2))) && (((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry186.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry190.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry188.2)))) = true := by decide +kernel

theorem case6SourceBlock51RowsPart8Item0 : case6RowOk ((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock51KeysPart8Item0 : decide (((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock51RowsPart8Item1 : case6RowOk ((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock51KeysPart8Item1 : decide (((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock51RowsPart8Item2 : case6RowOk ((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock51KeysPart8Item2 : decide (((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock51RowsPart8Item3 : case6RowOk ((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock51KeysPart8Item3 : decide (((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock51RowsPart8 : case6RowsForBlock51Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part8, List.all_cons, List.all_nil, case6SourceBlock51RowsPart8Item0, case6SourceBlock51RowsPart8Item1, case6SourceBlock51RowsPart8Item2, case6SourceBlock51RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart8 :
    case6RowsForBlock51Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart8Item0 (case6BoolAndTrue case6SourceBlock51KeysPart8Item1 (case6BoolAndTrue case6SourceBlock51KeysPart8Item2 (case6BoolAndTrue case6SourceBlock51KeysPart8Item3 rfl))))

theorem case6SourceBlock51RowsPart9Item0 : case6RowOk ((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock51KeysPart9Item0 : decide (((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock51RowsPart9Item1 : case6RowOk ((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock51KeysPart9Item1 : decide (((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock51RowsPart9Item2 : case6RowOk ((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock51KeysPart9Item2 : decide (((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock51RowsPart9Item3 : case6RowOk ((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock51KeysPart9Item3 : decide (((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock51RowsPart9 : case6RowsForBlock51Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part9, List.all_cons, List.all_nil, case6SourceBlock51RowsPart9Item0, case6SourceBlock51RowsPart9Item1, case6SourceBlock51RowsPart9Item2, case6SourceBlock51RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart9 :
    case6RowsForBlock51Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart9Item0 (case6BoolAndTrue case6SourceBlock51KeysPart9Item1 (case6BoolAndTrue case6SourceBlock51KeysPart9Item2 (case6BoolAndTrue case6SourceBlock51KeysPart9Item3 rfl))))

private theorem case6SourceBlock51RowsPart10Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry191.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry192.2)) && ((sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 51) case6BEntry194.2))) = true := by decide +kernel

theorem case6SourceBlock51RowsPart10Item0 : case6RowOk ((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart10Item0_batch).1).1)
theorem case6SourceBlock51KeysPart10Item0 : decide (((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock51RowsPart10Item1 : case6RowOk ((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart10Item0_batch).1).2)
theorem case6SourceBlock51KeysPart10Item1 : decide (((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock51RowsPart10Item2 : case6RowOk ((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart10Item0_batch).2).1)
theorem case6SourceBlock51KeysPart10Item2 : decide (((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock51RowsPart10Item3 : case6RowOk ((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock51RowsPart10Item0_batch).2).2)
theorem case6SourceBlock51KeysPart10Item3 : decide (((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock51RowsPart10 : case6RowsForBlock51Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock51Part10, List.all_cons, List.all_nil, case6SourceBlock51RowsPart10Item0, case6SourceBlock51RowsPart10Item1, case6SourceBlock51RowsPart10Item2, case6SourceBlock51RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock51KeysPart10 :
    case6RowsForBlock51Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((51,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock51KeysPart10Item0 (case6BoolAndTrue case6SourceBlock51KeysPart10Item1 (case6BoolAndTrue case6SourceBlock51KeysPart10Item2 (case6BoolAndTrue case6SourceBlock51KeysPart10Item3 rfl))))

theorem case6SourceBlock51Rows :
    case6RangeCheck case6ActualBlockRowsOK 51 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock51.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock51 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock51RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock51RowsPart0 p hp

theorem case6SourceBlock51Keys :
    case6RangeCheck case6ActualBlockKeysOK 51 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock51.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock51 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock51KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock51KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock52Enum :
    case6RangeCheck case6RowBlockCheck 52 1 = true :=
  case6BoundedRows_check 52 (by decide +kernel)

private theorem case6SourceBlock52RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry129.2)))) = true := by decide +kernel

theorem case6SourceBlock52RowsPart0Item0 : case6RowOk ((52,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock52KeysPart0Item0 : decide (((52,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock52RowsPart0Item1 : case6RowOk ((52,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock52KeysPart0Item1 : decide (((52,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock52RowsPart0Item2 : case6RowOk ((52,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock52KeysPart0Item2 : decide (((52,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock52RowsPart0Item3 : case6RowOk ((52,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock52KeysPart0Item3 : decide (((52,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock52RowsPart0 : case6RowsForBlock52Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part0, List.all_cons, List.all_nil, case6SourceBlock52RowsPart0Item0, case6SourceBlock52RowsPart0Item1, case6SourceBlock52RowsPart0Item2, case6SourceBlock52RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart0 :
    case6RowsForBlock52Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart0Item0 (case6BoolAndTrue case6SourceBlock52KeysPart0Item1 (case6BoolAndTrue case6SourceBlock52KeysPart0Item2 (case6BoolAndTrue case6SourceBlock52KeysPart0Item3 rfl))))

theorem case6SourceBlock52RowsPart1Item0 : case6RowOk ((52,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock52KeysPart1Item0 : decide (((52,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock52RowsPart1Item1 : case6RowOk ((52,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock52KeysPart1Item1 : decide (((52,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock52RowsPart1Item2 : case6RowOk ((52,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock52KeysPart1Item2 : decide (((52,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock52RowsPart1Item3 : case6RowOk ((52,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock52KeysPart1Item3 : decide (((52,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock52RowsPart1 : case6RowsForBlock52Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part1, List.all_cons, List.all_nil, case6SourceBlock52RowsPart1Item0, case6SourceBlock52RowsPart1Item1, case6SourceBlock52RowsPart1Item2, case6SourceBlock52RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart1 :
    case6RowsForBlock52Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart1Item0 (case6BoolAndTrue case6SourceBlock52KeysPart1Item1 (case6BoolAndTrue case6SourceBlock52KeysPart1Item2 (case6BoolAndTrue case6SourceBlock52KeysPart1Item3 rfl))))

private theorem case6SourceBlock52RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry130.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry131.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry137.2))) && (((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry180.2)))) = true := by decide +kernel

theorem case6SourceBlock52RowsPart2Item0 : case6RowOk ((52,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock52KeysPart2Item0 : decide (((52,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock52RowsPart2Item1 : case6RowOk ((52,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock52KeysPart2Item1 : decide (((52,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock52RowsPart2Item2 : case6RowOk ((52,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock52KeysPart2Item2 : decide (((52,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock52RowsPart2Item3 : case6RowOk ((52,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock52KeysPart2Item3 : decide (((52,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock52RowsPart2 : case6RowsForBlock52Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part2, List.all_cons, List.all_nil, case6SourceBlock52RowsPart2Item0, case6SourceBlock52RowsPart2Item1, case6SourceBlock52RowsPart2Item2, case6SourceBlock52RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart2 :
    case6RowsForBlock52Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart2Item0 (case6BoolAndTrue case6SourceBlock52KeysPart2Item1 (case6BoolAndTrue case6SourceBlock52KeysPart2Item2 (case6BoolAndTrue case6SourceBlock52KeysPart2Item3 rfl))))

theorem case6SourceBlock52RowsPart3Item0 : case6RowOk ((52,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock52KeysPart3Item0 : decide (((52,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock52RowsPart3Item1 : case6RowOk ((52,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock52KeysPart3Item1 : decide (((52,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock52RowsPart3Item2 : case6RowOk ((52,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock52KeysPart3Item2 : decide (((52,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock52RowsPart3Item3 : case6RowOk ((52,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock52KeysPart3Item3 : decide (((52,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock52RowsPart3 : case6RowsForBlock52Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part3, List.all_cons, List.all_nil, case6SourceBlock52RowsPart3Item0, case6SourceBlock52RowsPart3Item1, case6SourceBlock52RowsPart3Item2, case6SourceBlock52RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart3 :
    case6RowsForBlock52Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart3Item0 (case6BoolAndTrue case6SourceBlock52KeysPart3Item1 (case6BoolAndTrue case6SourceBlock52KeysPart3Item2 (case6BoolAndTrue case6SourceBlock52KeysPart3Item3 rfl))))

private theorem case6SourceBlock52RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry182.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry195.2))) && (((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry184.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry186.2)))) = true := by decide +kernel

theorem case6SourceBlock52RowsPart4Item0 : case6RowOk ((52,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock52KeysPart4Item0 : decide (((52,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock52RowsPart4Item1 : case6RowOk ((52,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock52KeysPart4Item1 : decide (((52,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock52RowsPart4Item2 : case6RowOk ((52,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock52KeysPart4Item2 : decide (((52,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock52RowsPart4Item3 : case6RowOk ((52,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock52KeysPart4Item3 : decide (((52,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock52RowsPart4 : case6RowsForBlock52Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part4, List.all_cons, List.all_nil, case6SourceBlock52RowsPart4Item0, case6SourceBlock52RowsPart4Item1, case6SourceBlock52RowsPart4Item2, case6SourceBlock52RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart4 :
    case6RowsForBlock52Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart4Item0 (case6BoolAndTrue case6SourceBlock52KeysPart4Item1 (case6BoolAndTrue case6SourceBlock52KeysPart4Item2 (case6BoolAndTrue case6SourceBlock52KeysPart4Item3 rfl))))

theorem case6SourceBlock52RowsPart5Item0 : case6RowOk ((52,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock52KeysPart5Item0 : decide (((52,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock52RowsPart5Item1 : case6RowOk ((52,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock52KeysPart5Item1 : decide (((52,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock52RowsPart5Item2 : case6RowOk ((52,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock52KeysPart5Item2 : decide (((52,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock52RowsPart5Item3 : case6RowOk ((52,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock52KeysPart5Item3 : decide (((52,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock52RowsPart5 : case6RowsForBlock52Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part5, List.all_cons, List.all_nil, case6SourceBlock52RowsPart5Item0, case6SourceBlock52RowsPart5Item1, case6SourceBlock52RowsPart5Item2, case6SourceBlock52RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart5 :
    case6RowsForBlock52Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart5Item0 (case6BoolAndTrue case6SourceBlock52KeysPart5Item1 (case6BoolAndTrue case6SourceBlock52KeysPart5Item2 (case6BoolAndTrue case6SourceBlock52KeysPart5Item3 rfl))))

private theorem case6SourceBlock52RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry190.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry196.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry188.2))) && (((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry191.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry197.2)) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry192.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry198.2)))) = true := by decide +kernel

theorem case6SourceBlock52RowsPart6Item0 : case6RowOk ((52,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock52KeysPart6Item0 : decide (((52,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock52RowsPart6Item1 : case6RowOk ((52,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock52KeysPart6Item1 : decide (((52,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock52RowsPart6Item2 : case6RowOk ((52,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock52KeysPart6Item2 : decide (((52,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock52RowsPart6Item3 : case6RowOk ((52,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock52KeysPart6Item3 : decide (((52,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock52RowsPart6 : case6RowsForBlock52Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part6, List.all_cons, List.all_nil, case6SourceBlock52RowsPart6Item0, case6SourceBlock52RowsPart6Item1, case6SourceBlock52RowsPart6Item2, case6SourceBlock52RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart6 :
    case6RowsForBlock52Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart6Item0 (case6BoolAndTrue case6SourceBlock52KeysPart6Item1 (case6BoolAndTrue case6SourceBlock52KeysPart6Item2 (case6BoolAndTrue case6SourceBlock52KeysPart6Item3 rfl))))

theorem case6SourceBlock52RowsPart7Item0 : case6RowOk ((52,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock52KeysPart7Item0 : decide (((52,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock52RowsPart7Item1 : case6RowOk ((52,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock52KeysPart7Item1 : decide (((52,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock52RowsPart7Item2 : case6RowOk ((52,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock52KeysPart7Item2 : decide (((52,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock52RowsPart7Item3 : case6RowOk ((52,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock52KeysPart7Item3 : decide (((52,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock52RowsPart7 : case6RowsForBlock52Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part7, List.all_cons, List.all_nil, case6SourceBlock52RowsPart7Item0, case6SourceBlock52RowsPart7Item1, case6SourceBlock52RowsPart7Item2, case6SourceBlock52RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart7 :
    case6RowsForBlock52Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart7Item0 (case6BoolAndTrue case6SourceBlock52KeysPart7Item1 (case6BoolAndTrue case6SourceBlock52KeysPart7Item2 (case6BoolAndTrue case6SourceBlock52KeysPart7Item3 rfl))))

private theorem case6SourceBlock52RowsPart8Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry193.2) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry199.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry200.2))) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry201.2) && ((sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry194.2) && (sparseRow (case6LookupBlock case6BlockCache 52) case6BEntry202.2)))) = true := by decide +kernel

theorem case6SourceBlock52RowsPart8Item0 : case6RowOk ((52,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart8Item0_batch).1).1)
theorem case6SourceBlock52KeysPart8Item0 : decide (((52,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock52RowsPart8Item1 : case6RowOk ((52,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock52KeysPart8Item1 : decide (((52,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock52RowsPart8Item2 : case6RowOk ((52,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock52KeysPart8Item2 : decide (((52,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock52RowsPart8Item3 : case6RowOk ((52,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart8Item0_batch).2).1)
theorem case6SourceBlock52KeysPart8Item3 : decide (((52,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock52RowsPart8 : case6RowsForBlock52Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part8, List.all_cons, List.all_nil, case6SourceBlock52RowsPart8Item0, case6SourceBlock52RowsPart8Item1, case6SourceBlock52RowsPart8Item2, case6SourceBlock52RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock52KeysPart8 :
    case6RowsForBlock52Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart8Item0 (case6BoolAndTrue case6SourceBlock52KeysPart8Item1 (case6BoolAndTrue case6SourceBlock52KeysPart8Item2 (case6BoolAndTrue case6SourceBlock52KeysPart8Item3 rfl))))

theorem case6SourceBlock52RowsPart9Item0 : case6RowOk ((52,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock52KeysPart9Item0 : decide (((52,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock52RowsPart9Item1 : case6RowOk ((52,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((52,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock52RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock52KeysPart9Item1 : decide (((52,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((52,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202 (by decide))

theorem case6SourceBlock52RowsPart9 : case6RowsForBlock52Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock52Part9, List.all_cons, List.all_nil, case6SourceBlock52RowsPart9Item0, case6SourceBlock52RowsPart9Item1, Bool.true_and]

theorem case6SourceBlock52KeysPart9 :
    case6RowsForBlock52Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((52,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock52KeysPart9Item0 (case6BoolAndTrue case6SourceBlock52KeysPart9Item1 rfl))

theorem case6SourceBlock52Rows :
    case6RangeCheck case6ActualBlockRowsOK 52 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock52.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock52 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock52RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock52RowsPart0 p hp

theorem case6SourceBlock52Keys :
    case6RangeCheck case6ActualBlockKeysOK 52 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock52.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock52 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock52KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock52KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock53Enum :
    case6RangeCheck case6RowBlockCheck 53 1 = true :=
  case6BoundedRows_check 53 (by decide +kernel)

private theorem case6SourceBlock53RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry129.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry178.2)))) = true := by decide +kernel

theorem case6SourceBlock53RowsPart0Item0 : case6RowOk ((53,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock53KeysPart0Item0 : decide (((53,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock53RowsPart0Item1 : case6RowOk ((53,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock53KeysPart0Item1 : decide (((53,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock53RowsPart0Item2 : case6RowOk ((53,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock53KeysPart0Item2 : decide (((53,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock53RowsPart0Item3 : case6RowOk ((53,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock53KeysPart0Item3 : decide (((53,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock53RowsPart0 : case6RowsForBlock53Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part0, List.all_cons, List.all_nil, case6SourceBlock53RowsPart0Item0, case6SourceBlock53RowsPart0Item1, case6SourceBlock53RowsPart0Item2, case6SourceBlock53RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart0 :
    case6RowsForBlock53Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart0Item0 (case6BoolAndTrue case6SourceBlock53KeysPart0Item1 (case6BoolAndTrue case6SourceBlock53KeysPart0Item2 (case6BoolAndTrue case6SourceBlock53KeysPart0Item3 rfl))))

theorem case6SourceBlock53RowsPart1Item0 : case6RowOk ((53,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock53KeysPart1Item0 : decide (((53,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock53RowsPart1Item1 : case6RowOk ((53,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock53KeysPart1Item1 : decide (((53,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock53RowsPart1Item2 : case6RowOk ((53,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock53KeysPart1Item2 : decide (((53,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock53RowsPart1Item3 : case6RowOk ((53,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock53KeysPart1Item3 : decide (((53,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock53RowsPart1 : case6RowsForBlock53Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part1, List.all_cons, List.all_nil, case6SourceBlock53RowsPart1Item0, case6SourceBlock53RowsPart1Item1, case6SourceBlock53RowsPart1Item2, case6SourceBlock53RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart1 :
    case6RowsForBlock53Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart1Item0 (case6BoolAndTrue case6SourceBlock53KeysPart1Item1 (case6BoolAndTrue case6SourceBlock53KeysPart1Item2 (case6BoolAndTrue case6SourceBlock53KeysPart1Item3 rfl))))

private theorem case6SourceBlock53RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry182.2))) && (((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry195.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry203.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry183.2)))) = true := by decide +kernel

theorem case6SourceBlock53RowsPart2Item0 : case6RowOk ((53,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock53KeysPart2Item0 : decide (((53,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock53RowsPart2Item1 : case6RowOk ((53,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock53KeysPart2Item1 : decide (((53,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock53RowsPart2Item2 : case6RowOk ((53,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock53KeysPart2Item2 : decide (((53,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock53RowsPart2Item3 : case6RowOk ((53,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock53KeysPart2Item3 : decide (((53,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock53RowsPart2 : case6RowsForBlock53Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part2, List.all_cons, List.all_nil, case6SourceBlock53RowsPart2Item0, case6SourceBlock53RowsPart2Item1, case6SourceBlock53RowsPart2Item2, case6SourceBlock53RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart2 :
    case6RowsForBlock53Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart2Item0 (case6BoolAndTrue case6SourceBlock53KeysPart2Item1 (case6BoolAndTrue case6SourceBlock53KeysPart2Item2 (case6BoolAndTrue case6SourceBlock53KeysPart2Item3 rfl))))

theorem case6SourceBlock53RowsPart3Item0 : case6RowOk ((53,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock53KeysPart3Item0 : decide (((53,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock53RowsPart3Item1 : case6RowOk ((53,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock53KeysPart3Item1 : decide (((53,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock53RowsPart3Item2 : case6RowOk ((53,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock53KeysPart3Item2 : decide (((53,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry203 case6BEntryMem203 (by decide))

theorem case6SourceBlock53RowsPart3Item3 : case6RowOk ((53,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock53KeysPart3Item3 : decide (((53,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock53RowsPart3 : case6RowsForBlock53Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part3, List.all_cons, List.all_nil, case6SourceBlock53RowsPart3Item0, case6SourceBlock53RowsPart3Item1, case6SourceBlock53RowsPart3Item2, case6SourceBlock53RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart3 :
    case6RowsForBlock53Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart3Item0 (case6BoolAndTrue case6SourceBlock53KeysPart3Item1 (case6BoolAndTrue case6SourceBlock53KeysPart3Item2 (case6BoolAndTrue case6SourceBlock53KeysPart3Item3 rfl))))

private theorem case6SourceBlock53RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry185.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry186.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry190.2))) && (((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry196.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry204.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry188.2)))) = true := by decide +kernel

theorem case6SourceBlock53RowsPart4Item0 : case6RowOk ((53,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock53KeysPart4Item0 : decide (((53,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock53RowsPart4Item1 : case6RowOk ((53,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock53KeysPart4Item1 : decide (((53,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock53RowsPart4Item2 : case6RowOk ((53,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock53KeysPart4Item2 : decide (((53,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock53RowsPart4Item3 : case6RowOk ((53,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock53KeysPart4Item3 : decide (((53,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock53RowsPart4 : case6RowsForBlock53Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part4, List.all_cons, List.all_nil, case6SourceBlock53RowsPart4Item0, case6SourceBlock53RowsPart4Item1, case6SourceBlock53RowsPart4Item2, case6SourceBlock53RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart4 :
    case6RowsForBlock53Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart4Item0 (case6BoolAndTrue case6SourceBlock53KeysPart4Item1 (case6BoolAndTrue case6SourceBlock53KeysPart4Item2 (case6BoolAndTrue case6SourceBlock53KeysPart4Item3 rfl))))

theorem case6SourceBlock53RowsPart5Item0 : case6RowOk ((53,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock53KeysPart5Item0 : decide (((53,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock53RowsPart5Item1 : case6RowOk ((53,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock53KeysPart5Item1 : decide (((53,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry204 case6BEntryMem204 (by decide))

theorem case6SourceBlock53RowsPart5Item2 : case6RowOk ((53,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock53KeysPart5Item2 : decide (((53,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock53RowsPart5Item3 : case6RowOk ((53,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock53KeysPart5Item3 : decide (((53,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock53RowsPart5 : case6RowsForBlock53Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part5, List.all_cons, List.all_nil, case6SourceBlock53RowsPart5Item0, case6SourceBlock53RowsPart5Item1, case6SourceBlock53RowsPart5Item2, case6SourceBlock53RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart5 :
    case6RowsForBlock53Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart5Item0 (case6BoolAndTrue case6SourceBlock53KeysPart5Item1 (case6BoolAndTrue case6SourceBlock53KeysPart5Item2 (case6BoolAndTrue case6SourceBlock53KeysPart5Item3 rfl))))

private theorem case6SourceBlock53RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry191.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry197.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry205.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry192.2))) && (((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry198.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry206.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry207.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry193.2)))) = true := by decide +kernel

theorem case6SourceBlock53RowsPart6Item0 : case6RowOk ((53,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock53KeysPart6Item0 : decide (((53,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock53RowsPart6Item1 : case6RowOk ((53,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock53KeysPart6Item1 : decide (((53,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock53RowsPart6Item2 : case6RowOk ((53,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock53KeysPart6Item2 : decide (((53,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry205 case6BEntryMem205 (by decide))

theorem case6SourceBlock53RowsPart6Item3 : case6RowOk ((53,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock53KeysPart6Item3 : decide (((53,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock53RowsPart6 : case6RowsForBlock53Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part6, List.all_cons, List.all_nil, case6SourceBlock53RowsPart6Item0, case6SourceBlock53RowsPart6Item1, case6SourceBlock53RowsPart6Item2, case6SourceBlock53RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart6 :
    case6RowsForBlock53Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart6Item0 (case6BoolAndTrue case6SourceBlock53KeysPart6Item1 (case6BoolAndTrue case6SourceBlock53KeysPart6Item2 (case6BoolAndTrue case6SourceBlock53KeysPart6Item3 rfl))))

theorem case6SourceBlock53RowsPart7Item0 : case6RowOk ((53,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock53KeysPart7Item0 : decide (((53,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock53RowsPart7Item1 : case6RowOk ((53,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock53KeysPart7Item1 : decide (((53,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry206 case6BEntryMem206 (by decide))

theorem case6SourceBlock53RowsPart7Item2 : case6RowOk ((53,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock53KeysPart7Item2 : decide (((53,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry207 case6BEntryMem207 (by decide))

theorem case6SourceBlock53RowsPart7Item3 : case6RowOk ((53,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock53KeysPart7Item3 : decide (((53,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock53RowsPart7 : case6RowsForBlock53Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part7, List.all_cons, List.all_nil, case6SourceBlock53RowsPart7Item0, case6SourceBlock53RowsPart7Item1, case6SourceBlock53RowsPart7Item2, case6SourceBlock53RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart7 :
    case6RowsForBlock53Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart7Item0 (case6BoolAndTrue case6SourceBlock53KeysPart7Item1 (case6BoolAndTrue case6SourceBlock53KeysPart7Item2 (case6BoolAndTrue case6SourceBlock53KeysPart7Item3 rfl))))

private theorem case6SourceBlock53RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry199.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry200.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry208.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry209.2))) && (((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry201.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry210.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry211.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry212.2)))) = true := by decide +kernel

theorem case6SourceBlock53RowsPart8Item0 : case6RowOk ((53,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock53KeysPart8Item0 : decide (((53,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock53RowsPart8Item1 : case6RowOk ((53,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock53KeysPart8Item1 : decide (((53,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock53RowsPart8Item2 : case6RowOk ((53,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock53KeysPart8Item2 : decide (((53,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock53RowsPart8Item3 : case6RowOk ((53,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock53KeysPart8Item3 : decide (((53,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209 (by decide))

theorem case6SourceBlock53RowsPart8 : case6RowsForBlock53Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part8, List.all_cons, List.all_nil, case6SourceBlock53RowsPart8Item0, case6SourceBlock53RowsPart8Item1, case6SourceBlock53RowsPart8Item2, case6SourceBlock53RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart8 :
    case6RowsForBlock53Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart8Item0 (case6BoolAndTrue case6SourceBlock53KeysPart8Item1 (case6BoolAndTrue case6SourceBlock53KeysPart8Item2 (case6BoolAndTrue case6SourceBlock53KeysPart8Item3 rfl))))

theorem case6SourceBlock53RowsPart9Item0 : case6RowOk ((53,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock53KeysPart9Item0 : decide (((53,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock53RowsPart9Item1 : case6RowOk ((53,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock53KeysPart9Item1 : decide (((53,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock53RowsPart9Item2 : case6RowOk ((53,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock53KeysPart9Item2 : decide (((53,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211 (by decide))

theorem case6SourceBlock53RowsPart9Item3 : case6RowOk ((53,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock53KeysPart9Item3 : decide (((53,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212 (by decide))

theorem case6SourceBlock53RowsPart9 : case6RowsForBlock53Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part9, List.all_cons, List.all_nil, case6SourceBlock53RowsPart9Item0, case6SourceBlock53RowsPart9Item1, case6SourceBlock53RowsPart9Item2, case6SourceBlock53RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart9 :
    case6RowsForBlock53Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart9Item0 (case6BoolAndTrue case6SourceBlock53KeysPart9Item1 (case6BoolAndTrue case6SourceBlock53KeysPart9Item2 (case6BoolAndTrue case6SourceBlock53KeysPart9Item3 rfl))))

private theorem case6SourceBlock53RowsPart10Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry213.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry194.2)) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry202.2) && ((sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry214.2) && (sparseRow (case6LookupBlock case6BlockCache 53) case6BEntry215.2)))) = true := by decide +kernel

theorem case6SourceBlock53RowsPart10Item0 : case6RowOk ((53,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart10Item0_batch).1).1)
theorem case6SourceBlock53KeysPart10Item0 : decide (((53,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213 (by decide))

theorem case6SourceBlock53RowsPart10Item1 : case6RowOk ((53,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart10Item0_batch).1).2)
theorem case6SourceBlock53KeysPart10Item1 : decide (((53,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry194 case6BEntryMem194 (by decide))

theorem case6SourceBlock53RowsPart10Item2 : case6RowOk ((53,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart10Item0_batch).2).1)
theorem case6SourceBlock53KeysPart10Item2 : decide (((53,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry202 case6BEntryMem202 (by decide))

theorem case6SourceBlock53RowsPart10Item3 : case6RowOk ((53,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry214 case6BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock53KeysPart10Item3 : decide (((53,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry214 case6BEntryMem214 (by decide))

theorem case6SourceBlock53RowsPart10 : case6RowsForBlock53Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part10, List.all_cons, List.all_nil, case6SourceBlock53RowsPart10Item0, case6SourceBlock53RowsPart10Item1, case6SourceBlock53RowsPart10Item2, case6SourceBlock53RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock53KeysPart10 :
    case6RowsForBlock53Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((53,⟨3,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart10Item0 (case6BoolAndTrue case6SourceBlock53KeysPart10Item1 (case6BoolAndTrue case6SourceBlock53KeysPart10Item2 (case6BoolAndTrue case6SourceBlock53KeysPart10Item3 rfl))))

theorem case6SourceBlock53RowsPart11Item0 : case6RowOk ((53,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((53,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry215 case6BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock53RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock53KeysPart11Item0 : decide (((53,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((53,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry215 case6BEntryMem215 (by decide))

theorem case6SourceBlock53RowsPart11 : case6RowsForBlock53Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock53Part11, List.all_cons, List.all_nil, case6SourceBlock53RowsPart11Item0, Bool.true_and]

theorem case6SourceBlock53KeysPart11 :
    case6RowsForBlock53Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨3,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock53KeysPart11Item0 rfl)

theorem case6SourceBlock53Rows :
    case6RangeCheck case6ActualBlockRowsOK 53 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock53.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock53 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock53RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock53RowsPart0 p hp

theorem case6SourceBlock53Keys :
    case6RangeCheck case6ActualBlockKeysOK 53 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock53.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock53 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock53KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock53KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
