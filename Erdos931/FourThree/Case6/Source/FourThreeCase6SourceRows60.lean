module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock60Enum :
    case6RangeCheck case6RowBlockCheck 60 1 = true :=
  case6BoundedRows_check 60 (by decide +kernel)

private theorem case6SourceBlock60RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry124.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry125.2)))) = true := by decide +kernel

theorem case6SourceBlock60RowsPart0Item0 : case6RowOk ((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock60KeysPart0Item0 : decide (((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock60RowsPart0Item1 : case6RowOk ((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock60KeysPart0Item1 : decide (((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock60RowsPart0Item2 : case6RowOk ((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock60KeysPart0Item2 : decide (((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock60RowsPart0Item3 : case6RowOk ((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock60KeysPart0Item3 : decide (((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock60RowsPart0 : case6RowsForBlock60Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part0, List.all_cons, List.all_nil, case6SourceBlock60RowsPart0Item0, case6SourceBlock60RowsPart0Item1, case6SourceBlock60RowsPart0Item2, case6SourceBlock60RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart0 :
    case6RowsForBlock60Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart0Item0 (case6BoolAndTrue case6SourceBlock60KeysPart0Item1 (case6BoolAndTrue case6SourceBlock60KeysPart0Item2 (case6BoolAndTrue case6SourceBlock60KeysPart0Item3 rfl))))

theorem case6SourceBlock60RowsPart1Item0 : case6RowOk ((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock60KeysPart1Item0 : decide (((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock60RowsPart1Item1 : case6RowOk ((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock60KeysPart1Item1 : decide (((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock60RowsPart1Item2 : case6RowOk ((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock60KeysPart1Item2 : decide (((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock60RowsPart1Item3 : case6RowOk ((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock60KeysPart1Item3 : decide (((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry125 case6BEntryMem125 (by decide))

theorem case6SourceBlock60RowsPart1 : case6RowsForBlock60Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part1, List.all_cons, List.all_nil, case6SourceBlock60RowsPart1Item0, case6SourceBlock60RowsPart1Item1, case6SourceBlock60RowsPart1Item2, case6SourceBlock60RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart1 :
    case6RowsForBlock60Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart1Item0 (case6BoolAndTrue case6SourceBlock60KeysPart1Item1 (case6BoolAndTrue case6SourceBlock60KeysPart1Item2 (case6BoolAndTrue case6SourceBlock60KeysPart1Item3 rfl))))

private theorem case6SourceBlock60RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry129.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry130.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry131.2))) && (((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry132.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry133.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry137.2)))) = true := by decide +kernel

theorem case6SourceBlock60RowsPart2Item0 : case6RowOk ((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock60KeysPart2Item0 : decide (((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock60RowsPart2Item1 : case6RowOk ((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock60KeysPart2Item1 : decide (((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock60RowsPart2Item2 : case6RowOk ((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock60KeysPart2Item2 : decide (((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock60RowsPart2Item3 : case6RowOk ((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock60KeysPart2Item3 : decide (((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock60RowsPart2 : case6RowsForBlock60Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part2, List.all_cons, List.all_nil, case6SourceBlock60RowsPart2Item0, case6SourceBlock60RowsPart2Item1, case6SourceBlock60RowsPart2Item2, case6SourceBlock60RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart2 :
    case6RowsForBlock60Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart2Item0 (case6BoolAndTrue case6SourceBlock60KeysPart2Item1 (case6BoolAndTrue case6SourceBlock60KeysPart2Item2 (case6BoolAndTrue case6SourceBlock60KeysPart2Item3 rfl))))

theorem case6SourceBlock60RowsPart3Item0 : case6RowOk ((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock60KeysPart3Item0 : decide (((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock60RowsPart3Item1 : case6RowOk ((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock60KeysPart3Item1 : decide (((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry133 case6BEntryMem133 (by decide))

theorem case6SourceBlock60RowsPart3Item2 : case6RowOk ((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock60KeysPart3Item2 : decide (((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock60RowsPart3Item3 : case6RowOk ((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock60KeysPart3Item3 : decide (((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock60RowsPart3 : case6RowsForBlock60Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part3, List.all_cons, List.all_nil, case6SourceBlock60RowsPart3Item0, case6SourceBlock60RowsPart3Item1, case6SourceBlock60RowsPart3Item2, case6SourceBlock60RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart3 :
    case6RowsForBlock60Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart3Item0 (case6BoolAndTrue case6SourceBlock60KeysPart3Item1 (case6BoolAndTrue case6SourceBlock60KeysPart3Item2 (case6BoolAndTrue case6SourceBlock60KeysPart3Item3 rfl))))

private theorem case6SourceBlock60RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry138.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry139.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry142.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry143.2))) && (((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry148.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry149.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry150.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry151.2)))) = true := by decide +kernel

theorem case6SourceBlock60RowsPart4Item0 : case6RowOk ((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock60KeysPart4Item0 : decide (((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock60RowsPart4Item1 : case6RowOk ((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock60KeysPart4Item1 : decide (((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry139 case6BEntryMem139 (by decide))

theorem case6SourceBlock60RowsPart4Item2 : case6RowOk ((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock60KeysPart4Item2 : decide (((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock60RowsPart4Item3 : case6RowOk ((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock60KeysPart4Item3 : decide (((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry143 case6BEntryMem143 (by decide))

theorem case6SourceBlock60RowsPart4 : case6RowsForBlock60Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part4, List.all_cons, List.all_nil, case6SourceBlock60RowsPart4Item0, case6SourceBlock60RowsPart4Item1, case6SourceBlock60RowsPart4Item2, case6SourceBlock60RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart4 :
    case6RowsForBlock60Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart4Item0 (case6BoolAndTrue case6SourceBlock60KeysPart4Item1 (case6BoolAndTrue case6SourceBlock60KeysPart4Item2 (case6BoolAndTrue case6SourceBlock60KeysPart4Item3 rfl))))

theorem case6SourceBlock60RowsPart5Item0 : case6RowOk ((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock60KeysPart5Item0 : decide (((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock60RowsPart5Item1 : case6RowOk ((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock60KeysPart5Item1 : decide (((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock60RowsPart5Item2 : case6RowOk ((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock60KeysPart5Item2 : decide (((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock60RowsPart5Item3 : case6RowOk ((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock60KeysPart5Item3 : decide (((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151 (by decide))

theorem case6SourceBlock60RowsPart5 : case6RowsForBlock60Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part5, List.all_cons, List.all_nil, case6SourceBlock60RowsPart5Item0, case6SourceBlock60RowsPart5Item1, case6SourceBlock60RowsPart5Item2, case6SourceBlock60RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart5 :
    case6RowsForBlock60Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart5Item0 (case6BoolAndTrue case6SourceBlock60KeysPart5Item1 (case6BoolAndTrue case6SourceBlock60KeysPart5Item2 (case6BoolAndTrue case6SourceBlock60KeysPart5Item3 rfl))))

private theorem case6SourceBlock60RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry152.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry155.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry156.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry157.2))) && (((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry160.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry164.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry165.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry177.2)))) = true := by decide +kernel

theorem case6SourceBlock60RowsPart6Item0 : case6RowOk ((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock60KeysPart6Item0 : decide (((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry152 case6BEntryMem152 (by decide))

theorem case6SourceBlock60RowsPart6Item1 : case6RowOk ((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock60KeysPart6Item1 : decide (((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock60RowsPart6Item2 : case6RowOk ((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock60KeysPart6Item2 : decide (((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156 (by decide))

theorem case6SourceBlock60RowsPart6Item3 : case6RowOk ((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock60KeysPart6Item3 : decide (((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry157 case6BEntryMem157 (by decide))

theorem case6SourceBlock60RowsPart6 : case6RowsForBlock60Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part6, List.all_cons, List.all_nil, case6SourceBlock60RowsPart6Item0, case6SourceBlock60RowsPart6Item1, case6SourceBlock60RowsPart6Item2, case6SourceBlock60RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart6 :
    case6RowsForBlock60Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart6Item0 (case6BoolAndTrue case6SourceBlock60KeysPart6Item1 (case6BoolAndTrue case6SourceBlock60KeysPart6Item2 (case6BoolAndTrue case6SourceBlock60KeysPart6Item3 rfl))))

theorem case6SourceBlock60RowsPart7Item0 : case6RowOk ((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock60KeysPart7Item0 : decide (((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry160 case6BEntryMem160 (by decide))

theorem case6SourceBlock60RowsPart7Item1 : case6RowOk ((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock60KeysPart7Item1 : decide (((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164 (by decide))

theorem case6SourceBlock60RowsPart7Item2 : case6RowOk ((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock60KeysPart7Item2 : decide (((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry165 case6BEntryMem165 (by decide))

theorem case6SourceBlock60RowsPart7Item3 : case6RowOk ((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock60KeysPart7Item3 : decide (((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock60RowsPart7 : case6RowsForBlock60Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part7, List.all_cons, List.all_nil, case6SourceBlock60RowsPart7Item0, case6SourceBlock60RowsPart7Item1, case6SourceBlock60RowsPart7Item2, case6SourceBlock60RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart7 :
    case6RowsForBlock60Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart7Item0 (case6BoolAndTrue case6SourceBlock60KeysPart7Item1 (case6BoolAndTrue case6SourceBlock60KeysPart7Item2 (case6BoolAndTrue case6SourceBlock60KeysPart7Item3 rfl))))

private theorem case6SourceBlock60RowsPart8Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry179.2)) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry180.2) && ((sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 60) case6BEntry184.2)))) = true := by decide +kernel

theorem case6SourceBlock60RowsPart8Item0 : case6RowOk ((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart8Item0_batch).1).1)
theorem case6SourceBlock60KeysPart8Item0 : decide (((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock60RowsPart8Item1 : case6RowOk ((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart8Item0_batch).1).2)
theorem case6SourceBlock60KeysPart8Item1 : decide (((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock60RowsPart8Item2 : case6RowOk ((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart8Item0_batch).2).1)
theorem case6SourceBlock60KeysPart8Item2 : decide (((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock60RowsPart8Item3 : case6RowOk ((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock60KeysPart8Item3 : decide (((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock60RowsPart8 : case6RowsForBlock60Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part8, List.all_cons, List.all_nil, case6SourceBlock60RowsPart8Item0, case6SourceBlock60RowsPart8Item1, case6SourceBlock60RowsPart8Item2, case6SourceBlock60RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock60KeysPart8 :
    case6RowsForBlock60Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((60,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart8Item0 (case6BoolAndTrue case6SourceBlock60KeysPart8Item1 (case6BoolAndTrue case6SourceBlock60KeysPart8Item2 (case6BoolAndTrue case6SourceBlock60KeysPart8Item3 rfl))))

theorem case6SourceBlock60RowsPart9Item0 : case6RowOk ((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock60RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock60KeysPart9Item0 : decide (((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock60RowsPart9 : case6RowsForBlock60Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock60Part9, List.all_cons, List.all_nil, case6SourceBlock60RowsPart9Item0, Bool.true_and]

theorem case6SourceBlock60KeysPart9 :
    case6RowsForBlock60Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock60KeysPart9Item0 rfl)

theorem case6SourceBlock60Rows :
    case6RangeCheck case6ActualBlockRowsOK 60 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock60.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock60 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock60RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock60RowsPart0 p hp

theorem case6SourceBlock60Keys :
    case6RangeCheck case6ActualBlockKeysOK 60 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock60.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock60 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock60KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock60KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock61Enum :
    case6RangeCheck case6RowBlockCheck 61 1 = true :=
  case6BoundedRows_check 61 (by decide +kernel)

private theorem case6SourceBlock61RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry129.2)))) = true := by decide +kernel

theorem case6SourceBlock61RowsPart0Item0 : case6RowOk ((61,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock61KeysPart0Item0 : decide (((61,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock61RowsPart0Item1 : case6RowOk ((61,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock61KeysPart0Item1 : decide (((61,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock61RowsPart0Item2 : case6RowOk ((61,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock61KeysPart0Item2 : decide (((61,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock61RowsPart0Item3 : case6RowOk ((61,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock61KeysPart0Item3 : decide (((61,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock61RowsPart0 : case6RowsForBlock61Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock61Part0, List.all_cons, List.all_nil, case6SourceBlock61RowsPart0Item0, case6SourceBlock61RowsPart0Item1, case6SourceBlock61RowsPart0Item2, case6SourceBlock61RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock61KeysPart0 :
    case6RowsForBlock61Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((61,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock61KeysPart0Item0 (case6BoolAndTrue case6SourceBlock61KeysPart0Item1 (case6BoolAndTrue case6SourceBlock61KeysPart0Item2 (case6BoolAndTrue case6SourceBlock61KeysPart0Item3 rfl))))

theorem case6SourceBlock61RowsPart1Item0 : case6RowOk ((61,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock61KeysPart1Item0 : decide (((61,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock61RowsPart1Item1 : case6RowOk ((61,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock61KeysPart1Item1 : decide (((61,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock61RowsPart1Item2 : case6RowOk ((61,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock61KeysPart1Item2 : decide (((61,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock61RowsPart1Item3 : case6RowOk ((61,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock61KeysPart1Item3 : decide (((61,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock61RowsPart1 : case6RowsForBlock61Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock61Part1, List.all_cons, List.all_nil, case6SourceBlock61RowsPart1Item0, case6SourceBlock61RowsPart1Item1, case6SourceBlock61RowsPart1Item2, case6SourceBlock61RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock61KeysPart1 :
    case6RowsForBlock61Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((61,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock61KeysPart1Item0 (case6BoolAndTrue case6SourceBlock61KeysPart1Item1 (case6BoolAndTrue case6SourceBlock61KeysPart1Item2 (case6BoolAndTrue case6SourceBlock61KeysPart1Item3 rfl))))

private theorem case6SourceBlock61RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry130.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry131.2)) && ((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry137.2))) && (((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry148.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry177.2)) && ((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry178.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry179.2)))) = true := by decide +kernel

theorem case6SourceBlock61RowsPart2Item0 : case6RowOk ((61,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock61KeysPart2Item0 : decide (((61,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock61RowsPart2Item1 : case6RowOk ((61,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock61KeysPart2Item1 : decide (((61,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock61RowsPart2Item2 : case6RowOk ((61,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock61KeysPart2Item2 : decide (((61,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock61RowsPart2Item3 : case6RowOk ((61,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock61KeysPart2Item3 : decide (((61,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock61RowsPart2 : case6RowsForBlock61Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock61Part2, List.all_cons, List.all_nil, case6SourceBlock61RowsPart2Item0, case6SourceBlock61RowsPart2Item1, case6SourceBlock61RowsPart2Item2, case6SourceBlock61RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock61KeysPart2 :
    case6RowsForBlock61Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((61,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock61KeysPart2Item0 (case6BoolAndTrue case6SourceBlock61KeysPart2Item1 (case6BoolAndTrue case6SourceBlock61KeysPart2Item2 (case6BoolAndTrue case6SourceBlock61KeysPart2Item3 rfl))))

theorem case6SourceBlock61RowsPart3Item0 : case6RowOk ((61,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock61KeysPart3Item0 : decide (((61,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock61RowsPart3Item1 : case6RowOk ((61,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock61KeysPart3Item1 : decide (((61,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock61RowsPart3Item2 : case6RowOk ((61,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock61KeysPart3Item2 : decide (((61,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock61RowsPart3Item3 : case6RowOk ((61,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock61KeysPart3Item3 : decide (((61,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock61RowsPart3 : case6RowsForBlock61Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock61Part3, List.all_cons, List.all_nil, case6SourceBlock61RowsPart3Item0, case6SourceBlock61RowsPart3Item1, case6SourceBlock61RowsPart3Item2, case6SourceBlock61RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock61KeysPart3 :
    case6RowsForBlock61Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((61,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock61KeysPart3Item0 (case6BoolAndTrue case6SourceBlock61KeysPart3Item1 (case6BoolAndTrue case6SourceBlock61KeysPart3Item2 (case6BoolAndTrue case6SourceBlock61KeysPart3Item3 rfl))))

private theorem case6SourceBlock61RowsPart4Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry180.2) && ((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry183.2))) && ((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry184.2) && ((sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 61) case6BEntry187.2)))) = true := by decide +kernel

theorem case6SourceBlock61RowsPart4Item0 : case6RowOk ((61,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart4Item0_batch).1).1)
theorem case6SourceBlock61KeysPart4Item0 : decide (((61,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock61RowsPart4Item1 : case6RowOk ((61,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock61KeysPart4Item1 : decide (((61,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock61RowsPart4Item2 : case6RowOk ((61,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock61KeysPart4Item2 : decide (((61,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock61RowsPart4Item3 : case6RowOk ((61,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart4Item0_batch).2).1)
theorem case6SourceBlock61KeysPart4Item3 : decide (((61,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock61RowsPart4 : case6RowsForBlock61Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock61Part4, List.all_cons, List.all_nil, case6SourceBlock61RowsPart4Item0, case6SourceBlock61RowsPart4Item1, case6SourceBlock61RowsPart4Item2, case6SourceBlock61RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock61KeysPart4 :
    case6RowsForBlock61Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((61,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock61KeysPart4Item0 (case6BoolAndTrue case6SourceBlock61KeysPart4Item1 (case6BoolAndTrue case6SourceBlock61KeysPart4Item2 (case6BoolAndTrue case6SourceBlock61KeysPart4Item3 rfl))))

theorem case6SourceBlock61RowsPart5Item0 : case6RowOk ((61,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock61KeysPart5Item0 : decide (((61,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock61RowsPart5Item1 : case6RowOk ((61,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((61,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock61RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock61KeysPart5Item1 : decide (((61,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((61,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock61RowsPart5 : case6RowsForBlock61Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock61Part5, List.all_cons, List.all_nil, case6SourceBlock61RowsPart5Item0, case6SourceBlock61RowsPart5Item1, Bool.true_and]

theorem case6SourceBlock61KeysPart5 :
    case6RowsForBlock61Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((61,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((61,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock61KeysPart5Item0 (case6BoolAndTrue case6SourceBlock61KeysPart5Item1 rfl))

theorem case6SourceBlock61Rows :
    case6RangeCheck case6ActualBlockRowsOK 61 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock61.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock61 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock61RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock61RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock61RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock61RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock61RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock61RowsPart0 p hp

theorem case6SourceBlock61Keys :
    case6RangeCheck case6ActualBlockKeysOK 61 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock61.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock61 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock61KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock61KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock61KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock61KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock61KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock61KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock62Enum :
    case6RangeCheck case6RowBlockCheck 62 1 = true :=
  case6BoundedRows_check 62 (by decide +kernel)

private theorem case6SourceBlock62RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry128.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry129.2)) && ((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry178.2)))) = true := by decide +kernel

theorem case6SourceBlock62RowsPart0Item0 : case6RowOk ((62,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock62KeysPart0Item0 : decide (((62,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock62RowsPart0Item1 : case6RowOk ((62,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock62KeysPart0Item1 : decide (((62,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock62RowsPart0Item2 : case6RowOk ((62,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock62KeysPart0Item2 : decide (((62,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock62RowsPart0Item3 : case6RowOk ((62,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock62KeysPart0Item3 : decide (((62,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock62RowsPart0 : case6RowsForBlock62Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock62Part0, List.all_cons, List.all_nil, case6SourceBlock62RowsPart0Item0, case6SourceBlock62RowsPart0Item1, case6SourceBlock62RowsPart0Item2, case6SourceBlock62RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock62KeysPart0 :
    case6RowsForBlock62Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((62,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock62KeysPart0Item0 (case6BoolAndTrue case6SourceBlock62KeysPart0Item1 (case6BoolAndTrue case6SourceBlock62KeysPart0Item2 (case6BoolAndTrue case6SourceBlock62KeysPart0Item3 rfl))))

theorem case6SourceBlock62RowsPart1Item0 : case6RowOk ((62,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock62KeysPart1Item0 : decide (((62,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock62RowsPart1Item1 : case6RowOk ((62,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock62KeysPart1Item1 : decide (((62,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock62RowsPart1Item2 : case6RowOk ((62,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock62KeysPart1Item2 : decide (((62,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock62RowsPart1Item3 : case6RowOk ((62,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock62KeysPart1Item3 : decide (((62,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock62RowsPart1 : case6RowsForBlock62Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock62Part1, List.all_cons, List.all_nil, case6SourceBlock62RowsPart1Item0, case6SourceBlock62RowsPart1Item1, case6SourceBlock62RowsPart1Item2, case6SourceBlock62RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock62KeysPart1 :
    case6RowsForBlock62Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((62,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock62KeysPart1Item0 (case6BoolAndTrue case6SourceBlock62KeysPart1Item1 (case6BoolAndTrue case6SourceBlock62KeysPart1Item2 (case6BoolAndTrue case6SourceBlock62KeysPart1Item3 rfl))))

private theorem case6SourceBlock62RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry182.2))) && (((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry184.2)) && ((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry186.2)))) = true := by decide +kernel

theorem case6SourceBlock62RowsPart2Item0 : case6RowOk ((62,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock62KeysPart2Item0 : decide (((62,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock62RowsPart2Item1 : case6RowOk ((62,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock62KeysPart2Item1 : decide (((62,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock62RowsPart2Item2 : case6RowOk ((62,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock62KeysPart2Item2 : decide (((62,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock62RowsPart2Item3 : case6RowOk ((62,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock62KeysPart2Item3 : decide (((62,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock62RowsPart2 : case6RowsForBlock62Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock62Part2, List.all_cons, List.all_nil, case6SourceBlock62RowsPart2Item0, case6SourceBlock62RowsPart2Item1, case6SourceBlock62RowsPart2Item2, case6SourceBlock62RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock62KeysPart2 :
    case6RowsForBlock62Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((62,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock62KeysPart2Item0 (case6BoolAndTrue case6SourceBlock62KeysPart2Item1 (case6BoolAndTrue case6SourceBlock62KeysPart2Item2 (case6BoolAndTrue case6SourceBlock62KeysPart2Item3 rfl))))

theorem case6SourceBlock62RowsPart3Item0 : case6RowOk ((62,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock62KeysPart3Item0 : decide (((62,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock62RowsPart3Item1 : case6RowOk ((62,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock62KeysPart3Item1 : decide (((62,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock62RowsPart3Item2 : case6RowOk ((62,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock62KeysPart3Item2 : decide (((62,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock62RowsPart3Item3 : case6RowOk ((62,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock62KeysPart3Item3 : decide (((62,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock62RowsPart3 : case6RowsForBlock62Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock62Part3, List.all_cons, List.all_nil, case6SourceBlock62RowsPart3Item0, case6SourceBlock62RowsPart3Item1, case6SourceBlock62RowsPart3Item2, case6SourceBlock62RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock62KeysPart3 :
    case6RowsForBlock62Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((62,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock62KeysPart3Item0 (case6BoolAndTrue case6SourceBlock62KeysPart3Item1 (case6BoolAndTrue case6SourceBlock62KeysPart3Item2 (case6BoolAndTrue case6SourceBlock62KeysPart3Item3 rfl))))

private theorem case6SourceBlock62RowsPart4Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry187.2) && ((sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry188.2) && (sparseRow (case6LookupBlock case6BlockCache 62) case6BEntry193.2))) = true := by decide +kernel

theorem case6SourceBlock62RowsPart4Item0 : case6RowOk ((62,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock62RowsPart4Item0_batch).1)
theorem case6SourceBlock62KeysPart4Item0 : decide (((62,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock62RowsPart4Item1 : case6RowOk ((62,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart4Item0_batch).2).1)
theorem case6SourceBlock62KeysPart4Item1 : decide (((62,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock62RowsPart4Item2 : case6RowOk ((62,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((62,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock62RowsPart4Item0_batch).2).2)
theorem case6SourceBlock62KeysPart4Item2 : decide (((62,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((62,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock62RowsPart4 : case6RowsForBlock62Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock62Part4, List.all_cons, List.all_nil, case6SourceBlock62RowsPart4Item0, case6SourceBlock62RowsPart4Item1, case6SourceBlock62RowsPart4Item2, Bool.true_and]

theorem case6SourceBlock62KeysPart4 :
    case6RowsForBlock62Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((62,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((62,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock62KeysPart4Item0 (case6BoolAndTrue case6SourceBlock62KeysPart4Item1 (case6BoolAndTrue case6SourceBlock62KeysPart4Item2 rfl)))

theorem case6SourceBlock62Rows :
    case6RangeCheck case6ActualBlockRowsOK 62 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock62.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock62 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock62RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock62RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock62RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock62RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock62RowsPart0 p hp

theorem case6SourceBlock62Keys :
    case6RangeCheck case6ActualBlockKeysOK 62 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock62.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock62 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock62KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock62KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock62KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock62KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock62KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock63Enum :
    case6RangeCheck case6RowBlockCheck 63 1 = true :=
  case6BoundedRows_check 63 (by decide +kernel)

private theorem case6SourceBlock63RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry178.2))) && (((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry180.2)) && ((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry182.2)))) = true := by decide +kernel

theorem case6SourceBlock63RowsPart0Item0 : case6RowOk ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock63KeysPart0Item0 : decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock63RowsPart0Item1 : case6RowOk ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock63KeysPart0Item1 : decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock63RowsPart0Item2 : case6RowOk ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock63KeysPart0Item2 : decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock63RowsPart0Item3 : case6RowOk ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock63KeysPart0Item3 : decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock63RowsPart0 : case6RowsForBlock63Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part0, List.all_cons, List.all_nil, case6SourceBlock63RowsPart0Item0, case6SourceBlock63RowsPart0Item1, case6SourceBlock63RowsPart0Item2, case6SourceBlock63RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart0 :
    case6RowsForBlock63Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart0Item0 (case6BoolAndTrue case6SourceBlock63KeysPart0Item1 (case6BoolAndTrue case6SourceBlock63KeysPart0Item2 (case6BoolAndTrue case6SourceBlock63KeysPart0Item3 rfl))))

theorem case6SourceBlock63RowsPart1Item0 : case6RowOk ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock63KeysPart1Item0 : decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock63RowsPart1Item1 : case6RowOk ((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock63KeysPart1Item1 : decide (((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock63RowsPart1Item2 : case6RowOk ((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock63KeysPart1Item2 : decide (((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock63RowsPart1Item3 : case6RowOk ((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock63KeysPart1Item3 : decide (((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock63RowsPart1 : case6RowsForBlock63Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part1, List.all_cons, List.all_nil, case6SourceBlock63RowsPart1Item0, case6SourceBlock63RowsPart1Item1, case6SourceBlock63RowsPart1Item2, case6SourceBlock63RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart1 :
    case6RowsForBlock63Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart1Item0 (case6BoolAndTrue case6SourceBlock63KeysPart1Item1 (case6BoolAndTrue case6SourceBlock63KeysPart1Item2 (case6BoolAndTrue case6SourceBlock63KeysPart1Item3 rfl))))

private theorem case6SourceBlock63RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry183.2)) && ((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry184.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry185.2))) && (((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry186.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry190.2)) && ((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry188.2)))) = true := by decide +kernel

theorem case6SourceBlock63RowsPart2Item0 : case6RowOk ((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock63KeysPart2Item0 : decide (((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock63RowsPart2Item1 : case6RowOk ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock63KeysPart2Item1 : decide (((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock63RowsPart2Item2 : case6RowOk ((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock63KeysPart2Item2 : decide (((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock63RowsPart2Item3 : case6RowOk ((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock63KeysPart2Item3 : decide (((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock63RowsPart2 : case6RowsForBlock63Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part2, List.all_cons, List.all_nil, case6SourceBlock63RowsPart2Item0, case6SourceBlock63RowsPart2Item1, case6SourceBlock63RowsPart2Item2, case6SourceBlock63RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart2 :
    case6RowsForBlock63Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart2Item0 (case6BoolAndTrue case6SourceBlock63KeysPart2Item1 (case6BoolAndTrue case6SourceBlock63KeysPart2Item2 (case6BoolAndTrue case6SourceBlock63KeysPart2Item3 rfl))))

theorem case6SourceBlock63RowsPart3Item0 : case6RowOk ((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock63KeysPart3Item0 : decide (((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock63RowsPart3Item1 : case6RowOk ((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock63KeysPart3Item1 : decide (((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock63RowsPart3Item2 : case6RowOk ((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock63KeysPart3Item2 : decide (((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock63RowsPart3Item3 : case6RowOk ((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock63KeysPart3Item3 : decide (((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock63RowsPart3 : case6RowsForBlock63Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part3, List.all_cons, List.all_nil, case6SourceBlock63RowsPart3Item0, case6SourceBlock63RowsPart3Item1, case6SourceBlock63RowsPart3Item2, case6SourceBlock63RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart3 :
    case6RowsForBlock63Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart3Item0 (case6BoolAndTrue case6SourceBlock63KeysPart3Item1 (case6BoolAndTrue case6SourceBlock63KeysPart3Item2 (case6BoolAndTrue case6SourceBlock63KeysPart3Item3 rfl))))

private theorem case6SourceBlock63RowsPart4Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry191.2) && ((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry192.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry193.2))) && ((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry199.2) && ((sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry200.2) && (sparseRow (case6LookupBlock case6BlockCache 63) case6BEntry201.2)))) = true := by decide +kernel

theorem case6SourceBlock63RowsPart4Item0 : case6RowOk ((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart4Item0_batch).1).1)
theorem case6SourceBlock63KeysPart4Item0 : decide (((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock63RowsPart4Item1 : case6RowOk ((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock63KeysPart4Item1 : decide (((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock63RowsPart4Item2 : case6RowOk ((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock63KeysPart4Item2 : decide (((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock63RowsPart4Item3 : case6RowOk ((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart4Item0_batch).2).1)
theorem case6SourceBlock63KeysPart4Item3 : decide (((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock63RowsPart4 : case6RowsForBlock63Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part4, List.all_cons, List.all_nil, case6SourceBlock63RowsPart4Item0, case6SourceBlock63RowsPart4Item1, case6SourceBlock63RowsPart4Item2, case6SourceBlock63RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock63KeysPart4 :
    case6RowsForBlock63Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart4Item0 (case6BoolAndTrue case6SourceBlock63KeysPart4Item1 (case6BoolAndTrue case6SourceBlock63KeysPart4Item2 (case6BoolAndTrue case6SourceBlock63KeysPart4Item3 rfl))))

theorem case6SourceBlock63RowsPart5Item0 : case6RowOk ((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock63KeysPart5Item0 : decide (((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock63RowsPart5Item1 : case6RowOk ((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock63RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock63KeysPart5Item1 : decide (((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock63RowsPart5 : case6RowsForBlock63Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock63Part5, List.all_cons, List.all_nil, case6SourceBlock63RowsPart5Item0, case6SourceBlock63RowsPart5Item1, Bool.true_and]

theorem case6SourceBlock63KeysPart5 :
    case6RowsForBlock63Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((63,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock63KeysPart5Item0 (case6BoolAndTrue case6SourceBlock63KeysPart5Item1 rfl))

theorem case6SourceBlock63Rows :
    case6RangeCheck case6ActualBlockRowsOK 63 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock63.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock63 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock63RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock63RowsPart0 p hp

theorem case6SourceBlock63Keys :
    case6RangeCheck case6ActualBlockKeysOK 63 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock63.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock63 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock63KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock63KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock64Enum :
    case6RangeCheck case6RowBlockCheck 64 1 = true :=
  case6BoundedRows_check 64 (by decide +kernel)

private theorem case6SourceBlock64RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry178.2)) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry180.2))) && (((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry181.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry182.2)) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry189.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry195.2)))) = true := by decide +kernel

theorem case6SourceBlock64RowsPart0Item0 : case6RowOk ((64,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock64KeysPart0Item0 : decide (((64,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock64RowsPart0Item1 : case6RowOk ((64,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock64KeysPart0Item1 : decide (((64,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock64RowsPart0Item2 : case6RowOk ((64,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock64KeysPart0Item2 : decide (((64,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock64RowsPart0Item3 : case6RowOk ((64,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock64KeysPart0Item3 : decide (((64,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry180 case6BEntryMem180 (by decide))

theorem case6SourceBlock64RowsPart0 : case6RowsForBlock64Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part0, List.all_cons, List.all_nil, case6SourceBlock64RowsPart0Item0, case6SourceBlock64RowsPart0Item1, case6SourceBlock64RowsPart0Item2, case6SourceBlock64RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock64KeysPart0 :
    case6RowsForBlock64Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart0Item0 (case6BoolAndTrue case6SourceBlock64KeysPart0Item1 (case6BoolAndTrue case6SourceBlock64KeysPart0Item2 (case6BoolAndTrue case6SourceBlock64KeysPart0Item3 rfl))))

theorem case6SourceBlock64RowsPart1Item0 : case6RowOk ((64,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock64KeysPart1Item0 : decide (((64,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry181 case6BEntryMem181 (by decide))

theorem case6SourceBlock64RowsPart1Item1 : case6RowOk ((64,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock64KeysPart1Item1 : decide (((64,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry182 case6BEntryMem182 (by decide))

theorem case6SourceBlock64RowsPart1Item2 : case6RowOk ((64,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock64KeysPart1Item2 : decide (((64,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry189 case6BEntryMem189 (by decide))

theorem case6SourceBlock64RowsPart1Item3 : case6RowOk ((64,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock64KeysPart1Item3 : decide (((64,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry195 case6BEntryMem195 (by decide))

theorem case6SourceBlock64RowsPart1 : case6RowsForBlock64Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part1, List.all_cons, List.all_nil, case6SourceBlock64RowsPart1Item0, case6SourceBlock64RowsPart1Item1, case6SourceBlock64RowsPart1Item2, case6SourceBlock64RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock64KeysPart1 :
    case6RowsForBlock64Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart1Item0 (case6BoolAndTrue case6SourceBlock64KeysPart1Item1 (case6BoolAndTrue case6SourceBlock64KeysPart1Item2 (case6BoolAndTrue case6SourceBlock64KeysPart1Item3 rfl))))

private theorem case6SourceBlock64RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry183.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry184.2)) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry185.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry186.2))) && (((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry190.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry196.2)) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry187.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry188.2)))) = true := by decide +kernel

theorem case6SourceBlock64RowsPart2Item0 : case6RowOk ((64,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock64KeysPart2Item0 : decide (((64,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock64RowsPart2Item1 : case6RowOk ((64,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock64KeysPart2Item1 : decide (((64,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry184 case6BEntryMem184 (by decide))

theorem case6SourceBlock64RowsPart2Item2 : case6RowOk ((64,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock64KeysPart2Item2 : decide (((64,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry185 case6BEntryMem185 (by decide))

theorem case6SourceBlock64RowsPart2Item3 : case6RowOk ((64,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock64KeysPart2Item3 : decide (((64,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry186 case6BEntryMem186 (by decide))

theorem case6SourceBlock64RowsPart2 : case6RowsForBlock64Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part2, List.all_cons, List.all_nil, case6SourceBlock64RowsPart2Item0, case6SourceBlock64RowsPart2Item1, case6SourceBlock64RowsPart2Item2, case6SourceBlock64RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock64KeysPart2 :
    case6RowsForBlock64Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart2Item0 (case6BoolAndTrue case6SourceBlock64KeysPart2Item1 (case6BoolAndTrue case6SourceBlock64KeysPart2Item2 (case6BoolAndTrue case6SourceBlock64KeysPart2Item3 rfl))))

theorem case6SourceBlock64RowsPart3Item0 : case6RowOk ((64,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock64KeysPart3Item0 : decide (((64,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry190 case6BEntryMem190 (by decide))

theorem case6SourceBlock64RowsPart3Item1 : case6RowOk ((64,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock64KeysPart3Item1 : decide (((64,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry196 case6BEntryMem196 (by decide))

theorem case6SourceBlock64RowsPart3Item2 : case6RowOk ((64,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock64KeysPart3Item2 : decide (((64,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry187 case6BEntryMem187 (by decide))

theorem case6SourceBlock64RowsPart3Item3 : case6RowOk ((64,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock64KeysPart3Item3 : decide (((64,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry188 case6BEntryMem188 (by decide))

theorem case6SourceBlock64RowsPart3 : case6RowsForBlock64Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part3, List.all_cons, List.all_nil, case6SourceBlock64RowsPart3Item0, case6SourceBlock64RowsPart3Item1, case6SourceBlock64RowsPart3Item2, case6SourceBlock64RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock64KeysPart3 :
    case6RowsForBlock64Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart3Item0 (case6BoolAndTrue case6SourceBlock64KeysPart3Item1 (case6BoolAndTrue case6SourceBlock64KeysPart3Item2 (case6BoolAndTrue case6SourceBlock64KeysPart3Item3 rfl))))

private theorem case6SourceBlock64RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry191.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry197.2)) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry192.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry198.2))) && (((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry193.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry199.2)) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry200.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry208.2)))) = true := by decide +kernel

theorem case6SourceBlock64RowsPart4Item0 : case6RowOk ((64,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock64KeysPart4Item0 : decide (((64,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry191 case6BEntryMem191 (by decide))

theorem case6SourceBlock64RowsPart4Item1 : case6RowOk ((64,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock64KeysPart4Item1 : decide (((64,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry197 case6BEntryMem197 (by decide))

theorem case6SourceBlock64RowsPart4Item2 : case6RowOk ((64,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock64KeysPart4Item2 : decide (((64,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry192 case6BEntryMem192 (by decide))

theorem case6SourceBlock64RowsPart4Item3 : case6RowOk ((64,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock64KeysPart4Item3 : decide (((64,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry198 case6BEntryMem198 (by decide))

theorem case6SourceBlock64RowsPart4 : case6RowsForBlock64Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part4, List.all_cons, List.all_nil, case6SourceBlock64RowsPart4Item0, case6SourceBlock64RowsPart4Item1, case6SourceBlock64RowsPart4Item2, case6SourceBlock64RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock64KeysPart4 :
    case6RowsForBlock64Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart4Item0 (case6BoolAndTrue case6SourceBlock64KeysPart4Item1 (case6BoolAndTrue case6SourceBlock64KeysPart4Item2 (case6BoolAndTrue case6SourceBlock64KeysPart4Item3 rfl))))

theorem case6SourceBlock64RowsPart5Item0 : case6RowOk ((64,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock64KeysPart5Item0 : decide (((64,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry193 case6BEntryMem193 (by decide))

theorem case6SourceBlock64RowsPart5Item1 : case6RowOk ((64,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock64KeysPart5Item1 : decide (((64,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry199 case6BEntryMem199 (by decide))

theorem case6SourceBlock64RowsPart5Item2 : case6RowOk ((64,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock64KeysPart5Item2 : decide (((64,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry200 case6BEntryMem200 (by decide))

theorem case6SourceBlock64RowsPart5Item3 : case6RowOk ((64,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock64KeysPart5Item3 : decide (((64,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry208 case6BEntryMem208 (by decide))

theorem case6SourceBlock64RowsPart5 : case6RowsForBlock64Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part5, List.all_cons, List.all_nil, case6SourceBlock64RowsPart5Item0, case6SourceBlock64RowsPart5Item1, case6SourceBlock64RowsPart5Item2, case6SourceBlock64RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock64KeysPart5 :
    case6RowsForBlock64Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart5Item0 (case6BoolAndTrue case6SourceBlock64KeysPart5Item1 (case6BoolAndTrue case6SourceBlock64KeysPart5Item2 (case6BoolAndTrue case6SourceBlock64KeysPart5Item3 rfl))))

private theorem case6SourceBlock64RowsPart6Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry209.2) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry201.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry210.2))) && (((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry211.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry212.2)) && ((sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry213.2) && (sparseRow (case6LookupBlock case6BlockCache 64) case6BEntry228.2)))) = true := by decide +kernel

theorem case6SourceBlock64RowsPart6Item0 : case6RowOk ((64,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart6Item0_batch).1).1)
theorem case6SourceBlock64KeysPart6Item0 : decide (((64,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry209 case6BEntryMem209 (by decide))

theorem case6SourceBlock64RowsPart6Item1 : case6RowOk ((64,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock64KeysPart6Item1 : decide (((64,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry201 case6BEntryMem201 (by decide))

theorem case6SourceBlock64RowsPart6Item2 : case6RowOk ((64,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock64KeysPart6Item2 : decide (((64,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry210 case6BEntryMem210 (by decide))

theorem case6SourceBlock64RowsPart6Item3 : case6RowOk ((64,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock64KeysPart6Item3 : decide (((64,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry211 case6BEntryMem211 (by decide))

theorem case6SourceBlock64RowsPart6 : case6RowsForBlock64Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part6, List.all_cons, List.all_nil, case6SourceBlock64RowsPart6Item0, case6SourceBlock64RowsPart6Item1, case6SourceBlock64RowsPart6Item2, case6SourceBlock64RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock64KeysPart6 :
    case6RowsForBlock64Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart6Item0 (case6BoolAndTrue case6SourceBlock64KeysPart6Item1 (case6BoolAndTrue case6SourceBlock64KeysPart6Item2 (case6BoolAndTrue case6SourceBlock64KeysPart6Item3 rfl))))

theorem case6SourceBlock64RowsPart7Item0 : case6RowOk ((64,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock64KeysPart7Item0 : decide (((64,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry212 case6BEntryMem212 (by decide))

theorem case6SourceBlock64RowsPart7Item1 : case6RowOk ((64,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock64KeysPart7Item1 : decide (((64,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry213 case6BEntryMem213 (by decide))

theorem case6SourceBlock64RowsPart7Item2 : case6RowOk ((64,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((64,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock64RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock64KeysPart7Item2 : decide (((64,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((64,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry228 case6BEntryMem228 (by decide))

theorem case6SourceBlock64RowsPart7 : case6RowsForBlock64Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock64Part7, List.all_cons, List.all_nil, case6SourceBlock64RowsPart7Item0, case6SourceBlock64RowsPart7Item1, case6SourceBlock64RowsPart7Item2, Bool.true_and]

theorem case6SourceBlock64KeysPart7 :
    case6RowsForBlock64Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨3,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((64,⟨3,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock64KeysPart7Item0 (case6BoolAndTrue case6SourceBlock64KeysPart7Item1 (case6BoolAndTrue case6SourceBlock64KeysPart7Item2 rfl)))

theorem case6SourceBlock64Rows :
    case6RangeCheck case6ActualBlockRowsOK 64 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock64.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock64 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock64RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock64RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock64RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock64RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock64RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock64RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock64RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock64RowsPart0 p hp

theorem case6SourceBlock64Keys :
    case6RangeCheck case6ActualBlockKeysOK 64 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock64.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock64 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock64KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock64KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock64KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock64KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock64KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock64KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock64KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock64KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock65Enum :
    case6RangeCheck case6RowBlockCheck 65 1 = true :=
  case6BoundedRows_check 65 (by decide +kernel)

private theorem case6SourceBlock65RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry119.2)) && ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry120.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry121.2))) && (((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry122.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry123.2)) && ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry124.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry128.2)))) = true := by decide +kernel

theorem case6SourceBlock65RowsPart0Item0 : case6RowOk ((65,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock65KeysPart0Item0 : decide (((65,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock65RowsPart0Item1 : case6RowOk ((65,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock65KeysPart0Item1 : decide (((65,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock65RowsPart0Item2 : case6RowOk ((65,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock65KeysPart0Item2 : decide (((65,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock65RowsPart0Item3 : case6RowOk ((65,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock65KeysPart0Item3 : decide (((65,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry121 case6BEntryMem121 (by decide))

theorem case6SourceBlock65RowsPart0 : case6RowsForBlock65Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock65Part0, List.all_cons, List.all_nil, case6SourceBlock65RowsPart0Item0, case6SourceBlock65RowsPart0Item1, case6SourceBlock65RowsPart0Item2, case6SourceBlock65RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock65KeysPart0 :
    case6RowsForBlock65Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock65KeysPart0Item0 (case6BoolAndTrue case6SourceBlock65KeysPart0Item1 (case6BoolAndTrue case6SourceBlock65KeysPart0Item2 (case6BoolAndTrue case6SourceBlock65KeysPart0Item3 rfl))))

theorem case6SourceBlock65RowsPart1Item0 : case6RowOk ((65,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock65KeysPart1Item0 : decide (((65,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry122 case6BEntryMem122 (by decide))

theorem case6SourceBlock65RowsPart1Item1 : case6RowOk ((65,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock65KeysPart1Item1 : decide (((65,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry123 case6BEntryMem123 (by decide))

theorem case6SourceBlock65RowsPart1Item2 : case6RowOk ((65,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock65KeysPart1Item2 : decide (((65,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry124 case6BEntryMem124 (by decide))

theorem case6SourceBlock65RowsPart1Item3 : case6RowOk ((65,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock65KeysPart1Item3 : decide (((65,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock65RowsPart1 : case6RowsForBlock65Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock65Part1, List.all_cons, List.all_nil, case6SourceBlock65RowsPart1Item0, case6SourceBlock65RowsPart1Item1, case6SourceBlock65RowsPart1Item2, case6SourceBlock65RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock65KeysPart1 :
    case6RowsForBlock65Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨3,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock65KeysPart1Item0 (case6BoolAndTrue case6SourceBlock65KeysPart1Item1 (case6BoolAndTrue case6SourceBlock65KeysPart1Item2 (case6BoolAndTrue case6SourceBlock65KeysPart1Item3 rfl))))

private theorem case6SourceBlock65RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry129.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry130.2)) && ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry131.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry132.2))) && (((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry136.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry137.2)) && ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry138.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry142.2)))) = true := by decide +kernel

theorem case6SourceBlock65RowsPart2Item0 : case6RowOk ((65,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock65KeysPart2Item0 : decide (((65,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry129 case6BEntryMem129 (by decide))

theorem case6SourceBlock65RowsPart2Item1 : case6RowOk ((65,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock65KeysPart2Item1 : decide (((65,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry130 case6BEntryMem130 (by decide))

theorem case6SourceBlock65RowsPart2Item2 : case6RowOk ((65,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock65KeysPart2Item2 : decide (((65,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry131 case6BEntryMem131 (by decide))

theorem case6SourceBlock65RowsPart2Item3 : case6RowOk ((65,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock65KeysPart2Item3 : decide (((65,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry132 case6BEntryMem132 (by decide))

theorem case6SourceBlock65RowsPart2 : case6RowsForBlock65Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock65Part2, List.all_cons, List.all_nil, case6SourceBlock65RowsPart2Item0, case6SourceBlock65RowsPart2Item1, case6SourceBlock65RowsPart2Item2, case6SourceBlock65RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock65KeysPart2 :
    case6RowsForBlock65Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨3,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock65KeysPart2Item0 (case6BoolAndTrue case6SourceBlock65KeysPart2Item1 (case6BoolAndTrue case6SourceBlock65KeysPart2Item2 (case6BoolAndTrue case6SourceBlock65KeysPart2Item3 rfl))))

theorem case6SourceBlock65RowsPart3Item0 : case6RowOk ((65,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock65KeysPart3Item0 : decide (((65,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry136 case6BEntryMem136 (by decide))

theorem case6SourceBlock65RowsPart3Item1 : case6RowOk ((65,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock65KeysPart3Item1 : decide (((65,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry137 case6BEntryMem137 (by decide))

theorem case6SourceBlock65RowsPart3Item2 : case6RowOk ((65,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock65KeysPart3Item2 : decide (((65,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry138 case6BEntryMem138 (by decide))

theorem case6SourceBlock65RowsPart3Item3 : case6RowOk ((65,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock65KeysPart3Item3 : decide (((65,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry142 case6BEntryMem142 (by decide))

theorem case6SourceBlock65RowsPart3 : case6RowsForBlock65Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock65Part3, List.all_cons, List.all_nil, case6SourceBlock65RowsPart3Item0, case6SourceBlock65RowsPart3Item1, case6SourceBlock65RowsPart3Item2, case6SourceBlock65RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock65KeysPart3 :
    case6RowsForBlock65Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨3,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock65KeysPart3Item0 (case6BoolAndTrue case6SourceBlock65KeysPart3Item1 (case6BoolAndTrue case6SourceBlock65KeysPart3Item2 (case6BoolAndTrue case6SourceBlock65KeysPart3Item3 rfl))))

private theorem case6SourceBlock65RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry148.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry149.2)) && ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry150.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry151.2))) && (((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry155.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry156.2)) && ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry164.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry177.2)))) = true := by decide +kernel

theorem case6SourceBlock65RowsPart4Item0 : case6RowOk ((65,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock65KeysPart4Item0 : decide (((65,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry148 case6BEntryMem148 (by decide))

theorem case6SourceBlock65RowsPart4Item1 : case6RowOk ((65,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock65KeysPart4Item1 : decide (((65,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry149 case6BEntryMem149 (by decide))

theorem case6SourceBlock65RowsPart4Item2 : case6RowOk ((65,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock65KeysPart4Item2 : decide (((65,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry150 case6BEntryMem150 (by decide))

theorem case6SourceBlock65RowsPart4Item3 : case6RowOk ((65,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock65KeysPart4Item3 : decide (((65,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry151 case6BEntryMem151 (by decide))

theorem case6SourceBlock65RowsPart4 : case6RowsForBlock65Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock65Part4, List.all_cons, List.all_nil, case6SourceBlock65RowsPart4Item0, case6SourceBlock65RowsPart4Item1, case6SourceBlock65RowsPart4Item2, case6SourceBlock65RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock65KeysPart4 :
    case6RowsForBlock65Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨3,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock65KeysPart4Item0 (case6BoolAndTrue case6SourceBlock65KeysPart4Item1 (case6BoolAndTrue case6SourceBlock65KeysPart4Item2 (case6BoolAndTrue case6SourceBlock65KeysPart4Item3 rfl))))

theorem case6SourceBlock65RowsPart5Item0 : case6RowOk ((65,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock65KeysPart5Item0 : decide (((65,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry155 case6BEntryMem155 (by decide))

theorem case6SourceBlock65RowsPart5Item1 : case6RowOk ((65,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock65KeysPart5Item1 : decide (((65,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry156 case6BEntryMem156 (by decide))

theorem case6SourceBlock65RowsPart5Item2 : case6RowOk ((65,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock65KeysPart5Item2 : decide (((65,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry164 case6BEntryMem164 (by decide))

theorem case6SourceBlock65RowsPart5Item3 : case6RowOk ((65,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock65KeysPart5Item3 : decide (((65,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock65RowsPart5 : case6RowsForBlock65Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock65Part5, List.all_cons, List.all_nil, case6SourceBlock65RowsPart5Item0, case6SourceBlock65RowsPart5Item1, case6SourceBlock65RowsPart5Item2, case6SourceBlock65RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock65KeysPart5 :
    case6RowsForBlock65Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨3,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock65KeysPart5Item0 (case6BoolAndTrue case6SourceBlock65KeysPart5Item1 (case6BoolAndTrue case6SourceBlock65KeysPart5Item2 (case6BoolAndTrue case6SourceBlock65KeysPart5Item3 rfl))))

private theorem case6SourceBlock65RowsPart6Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry178.2) && ((sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry179.2) && (sparseRow (case6LookupBlock case6BlockCache 65) case6BEntry183.2))) = true := by decide +kernel

theorem case6SourceBlock65RowsPart6Item0 : case6RowOk ((65,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock65RowsPart6Item0_batch).1)
theorem case6SourceBlock65KeysPart6Item0 : decide (((65,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock65RowsPart6Item1 : case6RowOk ((65,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart6Item0_batch).2).1)
theorem case6SourceBlock65KeysPart6Item1 : decide (((65,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry179 case6BEntryMem179 (by decide))

theorem case6SourceBlock65RowsPart6Item2 : case6RowOk ((65,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((65,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock65RowsPart6Item0_batch).2).2)
theorem case6SourceBlock65KeysPart6Item2 : decide (((65,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((65,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry183 case6BEntryMem183 (by decide))

theorem case6SourceBlock65RowsPart6 : case6RowsForBlock65Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock65Part6, List.all_cons, List.all_nil, case6SourceBlock65RowsPart6Item0, case6SourceBlock65RowsPart6Item1, case6SourceBlock65RowsPart6Item2, Bool.true_and]

theorem case6SourceBlock65KeysPart6 :
    case6RowsForBlock65Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((65,⟨3,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock65KeysPart6Item0 (case6BoolAndTrue case6SourceBlock65KeysPart6Item1 (case6BoolAndTrue case6SourceBlock65KeysPart6Item2 rfl)))

theorem case6SourceBlock65Rows :
    case6RangeCheck case6ActualBlockRowsOK 65 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock65.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock65 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock65RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock65RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock65RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock65RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock65RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock65RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock65RowsPart0 p hp

theorem case6SourceBlock65Keys :
    case6RangeCheck case6ActualBlockKeysOK 65 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock65.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock65 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock65KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock65KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock65KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock65KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock65KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock65KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock65KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
