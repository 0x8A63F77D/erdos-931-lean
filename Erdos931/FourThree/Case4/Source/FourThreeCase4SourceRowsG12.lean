module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock22Enum :
    case4RangeCheck case4RowBlockCheck 22 1 = true :=
  case4BoundedRows_check 22 (by decide +kernel)

private theorem case4SourceBlock22RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry80.2)))) = true := by decide +kernel

theorem case4SourceBlock22RowsPart0Item0 : case4RowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock22KeysPart0Item0 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock22RowsPart0Item1 : case4RowOk ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock22KeysPart0Item1 : decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock22RowsPart0Item2 : case4RowOk ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock22KeysPart0Item2 : decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock22RowsPart0Item3 : case4RowOk ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock22KeysPart0Item3 : decide (((22,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock22RowsPart0 : case4RowsForBlock22Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock22Part0, List.all_cons, List.all_nil, case4SourceBlock22RowsPart0Item0, case4SourceBlock22RowsPart0Item1, case4SourceBlock22RowsPart0Item2, case4SourceBlock22RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock22KeysPart0 :
    case4RowsForBlock22Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock22KeysPart0Item0 (case4BoolAndTrue case4SourceBlock22KeysPart0Item1 (case4BoolAndTrue case4SourceBlock22KeysPart0Item2 (case4BoolAndTrue case4SourceBlock22KeysPart0Item3 rfl))))

theorem case4SourceBlock22RowsPart1Item0 : case4RowOk ((22,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock22KeysPart1Item0 : decide (((22,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock22RowsPart1Item1 : case4RowOk ((22,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock22KeysPart1Item1 : decide (((22,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock22RowsPart1Item2 : case4RowOk ((22,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock22KeysPart1Item2 : decide (((22,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock22RowsPart1Item3 : case4RowOk ((22,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock22KeysPart1Item3 : decide (((22,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock22RowsPart1 : case4RowsForBlock22Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock22Part1, List.all_cons, List.all_nil, case4SourceBlock22RowsPart1Item0, case4SourceBlock22RowsPart1Item1, case4SourceBlock22RowsPart1Item2, case4SourceBlock22RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock22KeysPart1 :
    case4RowsForBlock22Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock22KeysPart1Item0 (case4BoolAndTrue case4SourceBlock22KeysPart1Item1 (case4BoolAndTrue case4SourceBlock22KeysPart1Item2 (case4BoolAndTrue case4SourceBlock22KeysPart1Item3 rfl))))

private theorem case4SourceBlock22RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry70.2)) && ((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry72.2))) && (((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry81.2)) && ((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry75.2)))) = true := by decide +kernel

theorem case4SourceBlock22RowsPart2Item0 : case4RowOk ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock22KeysPart2Item0 : decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock22RowsPart2Item1 : case4RowOk ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock22KeysPart2Item1 : decide (((22,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock22RowsPart2Item2 : case4RowOk ((22,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock22KeysPart2Item2 : decide (((22,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock22RowsPart2Item3 : case4RowOk ((22,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock22KeysPart2Item3 : decide (((22,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock22RowsPart2 : case4RowsForBlock22Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock22Part2, List.all_cons, List.all_nil, case4SourceBlock22RowsPart2Item0, case4SourceBlock22RowsPart2Item1, case4SourceBlock22RowsPart2Item2, case4SourceBlock22RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock22KeysPart2 :
    case4RowsForBlock22Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock22KeysPart2Item0 (case4BoolAndTrue case4SourceBlock22KeysPart2Item1 (case4BoolAndTrue case4SourceBlock22KeysPart2Item2 (case4BoolAndTrue case4SourceBlock22KeysPart2Item3 rfl))))

theorem case4SourceBlock22RowsPart3Item0 : case4RowOk ((22,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock22KeysPart3Item0 : decide (((22,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock22RowsPart3Item1 : case4RowOk ((22,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock22KeysPart3Item1 : decide (((22,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock22RowsPart3Item2 : case4RowOk ((22,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock22KeysPart3Item2 : decide (((22,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock22RowsPart3Item3 : case4RowOk ((22,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock22KeysPart3Item3 : decide (((22,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock22RowsPart3 : case4RowsForBlock22Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock22Part3, List.all_cons, List.all_nil, case4SourceBlock22RowsPart3Item0, case4SourceBlock22RowsPart3Item1, case4SourceBlock22RowsPart3Item2, case4SourceBlock22RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock22KeysPart3 :
    case4RowsForBlock22Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock22KeysPart3Item0 (case4BoolAndTrue case4SourceBlock22KeysPart3Item1 (case4BoolAndTrue case4SourceBlock22KeysPart3Item2 (case4BoolAndTrue case4SourceBlock22KeysPart3Item3 rfl))))

private theorem case4SourceBlock22RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry82.2)) && ((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry83.2))) && (((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry92.2)) && ((sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 22) case4BEntry102.2)))) = true := by decide +kernel

theorem case4SourceBlock22RowsPart4Item0 : case4RowOk ((22,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock22KeysPart4Item0 : decide (((22,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock22RowsPart4Item1 : case4RowOk ((22,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock22KeysPart4Item1 : decide (((22,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock22RowsPart4Item2 : case4RowOk ((22,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock22KeysPart4Item2 : decide (((22,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock22RowsPart4Item3 : case4RowOk ((22,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock22KeysPart4Item3 : decide (((22,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock22RowsPart4 : case4RowsForBlock22Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock22Part4, List.all_cons, List.all_nil, case4SourceBlock22RowsPart4Item0, case4SourceBlock22RowsPart4Item1, case4SourceBlock22RowsPart4Item2, case4SourceBlock22RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock22KeysPart4 :
    case4RowsForBlock22Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock22KeysPart4Item0 (case4BoolAndTrue case4SourceBlock22KeysPart4Item1 (case4BoolAndTrue case4SourceBlock22KeysPart4Item2 (case4BoolAndTrue case4SourceBlock22KeysPart4Item3 rfl))))

theorem case4SourceBlock22RowsPart5Item0 : case4RowOk ((22,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock22KeysPart5Item0 : decide (((22,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock22RowsPart5Item1 : case4RowOk ((22,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock22KeysPart5Item1 : decide (((22,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock22RowsPart5Item2 : case4RowOk ((22,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock22KeysPart5Item2 : decide (((22,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock22RowsPart5Item3 : case4RowOk ((22,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((22,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock22RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock22KeysPart5Item3 : decide (((22,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((22,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock22RowsPart5 : case4RowsForBlock22Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock22Part5, List.all_cons, List.all_nil, case4SourceBlock22RowsPart5Item0, case4SourceBlock22RowsPart5Item1, case4SourceBlock22RowsPart5Item2, case4SourceBlock22RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock22KeysPart5 :
    case4RowsForBlock22Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((22,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock22KeysPart5Item0 (case4BoolAndTrue case4SourceBlock22KeysPart5Item1 (case4BoolAndTrue case4SourceBlock22KeysPart5Item2 (case4BoolAndTrue case4SourceBlock22KeysPart5Item3 rfl))))

theorem case4SourceBlock22Rows :
    case4RangeCheck case4ActualBlockRowsOK 22 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock22.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock22RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock22RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock22RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock22RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock22RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock22RowsPart0 p hp

theorem case4SourceBlock22Keys :
    case4RangeCheck case4ActualBlockKeysOK 22 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock22.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock22KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock22KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock22KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock22KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock22KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock22KeysPart0 p hp


theorem case4SourceBlock23Enum :
    case4RangeCheck case4RowBlockCheck 23 1 = true :=
  case4BoundedRows_check 23 (by decide +kernel)

private theorem case4SourceBlock23RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry80.2)))) = true := by decide +kernel

theorem case4SourceBlock23RowsPart0Item0 : case4RowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock23KeysPart0Item0 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock23RowsPart0Item1 : case4RowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock23KeysPart0Item1 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock23RowsPart0Item2 : case4RowOk ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock23KeysPart0Item2 : decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock23RowsPart0Item3 : case4RowOk ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock23KeysPart0Item3 : decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock23RowsPart0 : case4RowsForBlock23Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part0, List.all_cons, List.all_nil, case4SourceBlock23RowsPart0Item0, case4SourceBlock23RowsPart0Item1, case4SourceBlock23RowsPart0Item2, case4SourceBlock23RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart0 :
    case4RowsForBlock23Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart0Item0 (case4BoolAndTrue case4SourceBlock23KeysPart0Item1 (case4BoolAndTrue case4SourceBlock23KeysPart0Item2 (case4BoolAndTrue case4SourceBlock23KeysPart0Item3 rfl))))

theorem case4SourceBlock23RowsPart1Item0 : case4RowOk ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock23KeysPart1Item0 : decide (((23,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock23RowsPart1Item1 : case4RowOk ((23,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock23KeysPart1Item1 : decide (((23,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock23RowsPart1Item2 : case4RowOk ((23,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock23KeysPart1Item2 : decide (((23,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock23RowsPart1Item3 : case4RowOk ((23,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock23KeysPart1Item3 : decide (((23,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock23RowsPart1 : case4RowsForBlock23Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part1, List.all_cons, List.all_nil, case4SourceBlock23RowsPart1Item0, case4SourceBlock23RowsPart1Item1, case4SourceBlock23RowsPart1Item2, case4SourceBlock23RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart1 :
    case4RowsForBlock23Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart1Item0 (case4BoolAndTrue case4SourceBlock23KeysPart1Item1 (case4BoolAndTrue case4SourceBlock23KeysPart1Item2 (case4BoolAndTrue case4SourceBlock23KeysPart1Item3 rfl))))

private theorem case4SourceBlock23RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry86.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry71.2))) && (((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry73.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry87.2)))) = true := by decide +kernel

theorem case4SourceBlock23RowsPart2Item0 : case4RowOk ((23,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock23KeysPart2Item0 : decide (((23,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock23RowsPart2Item1 : case4RowOk ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock23KeysPart2Item1 : decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock23RowsPart2Item2 : case4RowOk ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock23KeysPart2Item2 : decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock23RowsPart2Item3 : case4RowOk ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock23KeysPart2Item3 : decide (((23,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock23RowsPart2 : case4RowsForBlock23Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part2, List.all_cons, List.all_nil, case4SourceBlock23RowsPart2Item0, case4SourceBlock23RowsPart2Item1, case4SourceBlock23RowsPart2Item2, case4SourceBlock23RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart2 :
    case4RowsForBlock23Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart2Item0 (case4BoolAndTrue case4SourceBlock23KeysPart2Item1 (case4BoolAndTrue case4SourceBlock23KeysPart2Item2 (case4BoolAndTrue case4SourceBlock23KeysPart2Item3 rfl))))

theorem case4SourceBlock23RowsPart3Item0 : case4RowOk ((23,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock23KeysPart3Item0 : decide (((23,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock23RowsPart3Item1 : case4RowOk ((23,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock23KeysPart3Item1 : decide (((23,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock23RowsPart3Item2 : case4RowOk ((23,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock23KeysPart3Item2 : decide (((23,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock23RowsPart3Item3 : case4RowOk ((23,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock23KeysPart3Item3 : decide (((23,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock23RowsPart3 : case4RowsForBlock23Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part3, List.all_cons, List.all_nil, case4SourceBlock23RowsPart3Item0, case4SourceBlock23RowsPart3Item1, case4SourceBlock23RowsPart3Item2, case4SourceBlock23RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart3 :
    case4RowsForBlock23Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart3Item0 (case4BoolAndTrue case4SourceBlock23KeysPart3Item1 (case4BoolAndTrue case4SourceBlock23KeysPart3Item2 (case4BoolAndTrue case4SourceBlock23KeysPart3Item3 rfl))))

private theorem case4SourceBlock23RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry75.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry82.2))) && (((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry88.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry77.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry89.2)))) = true := by decide +kernel

theorem case4SourceBlock23RowsPart4Item0 : case4RowOk ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock23KeysPart4Item0 : decide (((23,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock23RowsPart4Item1 : case4RowOk ((23,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock23KeysPart4Item1 : decide (((23,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock23RowsPart4Item2 : case4RowOk ((23,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock23KeysPart4Item2 : decide (((23,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock23RowsPart4Item3 : case4RowOk ((23,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock23KeysPart4Item3 : decide (((23,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock23RowsPart4 : case4RowsForBlock23Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part4, List.all_cons, List.all_nil, case4SourceBlock23RowsPart4Item0, case4SourceBlock23RowsPart4Item1, case4SourceBlock23RowsPart4Item2, case4SourceBlock23RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart4 :
    case4RowsForBlock23Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart4Item0 (case4BoolAndTrue case4SourceBlock23KeysPart4Item1 (case4BoolAndTrue case4SourceBlock23KeysPart4Item2 (case4BoolAndTrue case4SourceBlock23KeysPart4Item3 rfl))))

theorem case4SourceBlock23RowsPart5Item0 : case4RowOk ((23,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock23KeysPart5Item0 : decide (((23,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock23RowsPart5Item1 : case4RowOk ((23,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock23KeysPart5Item1 : decide (((23,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock23RowsPart5Item2 : case4RowOk ((23,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock23KeysPart5Item2 : decide (((23,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock23RowsPart5Item3 : case4RowOk ((23,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock23KeysPart5Item3 : decide (((23,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock23RowsPart5 : case4RowsForBlock23Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part5, List.all_cons, List.all_nil, case4SourceBlock23RowsPart5Item0, case4SourceBlock23RowsPart5Item1, case4SourceBlock23RowsPart5Item2, case4SourceBlock23RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart5 :
    case4RowsForBlock23Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart5Item0 (case4BoolAndTrue case4SourceBlock23KeysPart5Item1 (case4BoolAndTrue case4SourceBlock23KeysPart5Item2 (case4BoolAndTrue case4SourceBlock23KeysPart5Item3 rfl))))

private theorem case4SourceBlock23RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry90.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry91.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry92.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry100.2))) && (((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry101.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry113.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry102.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry103.2)))) = true := by decide +kernel

theorem case4SourceBlock23RowsPart6Item0 : case4RowOk ((23,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock23KeysPart6Item0 : decide (((23,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock23RowsPart6Item1 : case4RowOk ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock23KeysPart6Item1 : decide (((23,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock23RowsPart6Item2 : case4RowOk ((23,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock23KeysPart6Item2 : decide (((23,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock23RowsPart6Item3 : case4RowOk ((23,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock23KeysPart6Item3 : decide (((23,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock23RowsPart6 : case4RowsForBlock23Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part6, List.all_cons, List.all_nil, case4SourceBlock23RowsPart6Item0, case4SourceBlock23RowsPart6Item1, case4SourceBlock23RowsPart6Item2, case4SourceBlock23RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart6 :
    case4RowsForBlock23Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart6Item0 (case4BoolAndTrue case4SourceBlock23KeysPart6Item1 (case4BoolAndTrue case4SourceBlock23KeysPart6Item2 (case4BoolAndTrue case4SourceBlock23KeysPart6Item3 rfl))))

theorem case4SourceBlock23RowsPart7Item0 : case4RowOk ((23,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock23KeysPart7Item0 : decide (((23,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock23RowsPart7Item1 : case4RowOk ((23,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock23KeysPart7Item1 : decide (((23,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113 (by decide))

theorem case4SourceBlock23RowsPart7Item2 : case4RowOk ((23,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock23KeysPart7Item2 : decide (((23,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock23RowsPart7Item3 : case4RowOk ((23,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock23KeysPart7Item3 : decide (((23,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock23RowsPart7 : case4RowsForBlock23Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part7, List.all_cons, List.all_nil, case4SourceBlock23RowsPart7Item0, case4SourceBlock23RowsPart7Item1, case4SourceBlock23RowsPart7Item2, case4SourceBlock23RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart7 :
    case4RowsForBlock23Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart7Item0 (case4BoolAndTrue case4SourceBlock23KeysPart7Item1 (case4BoolAndTrue case4SourceBlock23KeysPart7Item2 (case4BoolAndTrue case4SourceBlock23KeysPart7Item3 rfl))))

private theorem case4SourceBlock23RowsPart8Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry115.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry117.2)) && ((sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry119.2) && (sparseRow (case4LookupBlock case4BlockCache 23) case4BEntry78.2))) = true := by decide +kernel

theorem case4SourceBlock23RowsPart8Item0 : case4RowOk ((23,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart8Item0_batch).1).1)
theorem case4SourceBlock23KeysPart8Item0 : decide (((23,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115 (by decide))

theorem case4SourceBlock23RowsPart8Item1 : case4RowOk ((23,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart8Item0_batch).1).2)
theorem case4SourceBlock23KeysPart8Item1 : decide (((23,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117 (by decide))

theorem case4SourceBlock23RowsPart8Item2 : case4RowOk ((23,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart8Item0_batch).2).1)
theorem case4SourceBlock23KeysPart8Item2 : decide (((23,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119 (by decide))

theorem case4SourceBlock23RowsPart8Item3 : case4RowOk ((23,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((23,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock23RowsPart8Item0_batch).2).2)
theorem case4SourceBlock23KeysPart8Item3 : decide (((23,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((23,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock23RowsPart8 : case4RowsForBlock23Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock23Part8, List.all_cons, List.all_nil, case4SourceBlock23RowsPart8Item0, case4SourceBlock23RowsPart8Item1, case4SourceBlock23RowsPart8Item2, case4SourceBlock23RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock23KeysPart8 :
    case4RowsForBlock23Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((23,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock23KeysPart8Item0 (case4BoolAndTrue case4SourceBlock23KeysPart8Item1 (case4BoolAndTrue case4SourceBlock23KeysPart8Item2 (case4BoolAndTrue case4SourceBlock23KeysPart8Item3 rfl))))

theorem case4SourceBlock23Rows :
    case4RangeCheck case4ActualBlockRowsOK 23 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock23.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock23RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock23RowsPart0 p hp

theorem case4SourceBlock23Keys :
    case4RangeCheck case4ActualBlockKeysOK 23 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock23.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock23KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock23KeysPart0 p hp


theorem case4SourceBlock24Enum :
    case4RangeCheck case4RowBlockCheck 24 1 = true :=
  case4BoundedRows_check 24 (by decide +kernel)

private theorem case4SourceBlock24RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry11.2)))) = true := by decide +kernel

theorem case4SourceBlock24RowsPart0Item0 : case4RowOk ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock24KeysPart0Item0 : decide (((24,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock24RowsPart0Item1 : case4RowOk ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock24KeysPart0Item1 : decide (((24,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock24RowsPart0Item2 : case4RowOk ((24,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock24KeysPart0Item2 : decide (((24,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock24RowsPart0Item3 : case4RowOk ((24,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock24KeysPart0Item3 : decide (((24,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock24RowsPart0 : case4RowsForBlock24Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock24Part0, List.all_cons, List.all_nil, case4SourceBlock24RowsPart0Item0, case4SourceBlock24RowsPart0Item1, case4SourceBlock24RowsPart0Item2, case4SourceBlock24RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock24KeysPart0 :
    case4RowsForBlock24Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock24KeysPart0Item0 (case4BoolAndTrue case4SourceBlock24KeysPart0Item1 (case4BoolAndTrue case4SourceBlock24KeysPart0Item2 (case4BoolAndTrue case4SourceBlock24KeysPart0Item3 rfl))))

theorem case4SourceBlock24RowsPart1Item0 : case4RowOk ((24,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock24KeysPart1Item0 : decide (((24,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock24RowsPart1Item1 : case4RowOk ((24,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock24KeysPart1Item1 : decide (((24,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock24RowsPart1Item2 : case4RowOk ((24,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock24KeysPart1Item2 : decide (((24,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock24RowsPart1Item3 : case4RowOk ((24,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock24KeysPart1Item3 : decide (((24,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock24RowsPart1 : case4RowsForBlock24Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock24Part1, List.all_cons, List.all_nil, case4SourceBlock24RowsPart1Item0, case4SourceBlock24RowsPart1Item1, case4SourceBlock24RowsPart1Item2, case4SourceBlock24RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock24KeysPart1 :
    case4RowsForBlock24Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock24KeysPart1Item0 (case4BoolAndTrue case4SourceBlock24KeysPart1Item1 (case4BoolAndTrue case4SourceBlock24KeysPart1Item2 (case4BoolAndTrue case4SourceBlock24KeysPart1Item3 rfl))))

private theorem case4SourceBlock24RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry13.2)) && ((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry14.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry15.2))) && (((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry21.2)) && ((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry27.2)))) = true := by decide +kernel

theorem case4SourceBlock24RowsPart2Item0 : case4RowOk ((24,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock24KeysPart2Item0 : decide (((24,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock24RowsPart2Item1 : case4RowOk ((24,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock24KeysPart2Item1 : decide (((24,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock24RowsPart2Item2 : case4RowOk ((24,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock24KeysPart2Item2 : decide (((24,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock24RowsPart2Item3 : case4RowOk ((24,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock24KeysPart2Item3 : decide (((24,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock24RowsPart2 : case4RowsForBlock24Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock24Part2, List.all_cons, List.all_nil, case4SourceBlock24RowsPart2Item0, case4SourceBlock24RowsPart2Item1, case4SourceBlock24RowsPart2Item2, case4SourceBlock24RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock24KeysPart2 :
    case4RowsForBlock24Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock24KeysPart2Item0 (case4BoolAndTrue case4SourceBlock24KeysPart2Item1 (case4BoolAndTrue case4SourceBlock24KeysPart2Item2 (case4BoolAndTrue case4SourceBlock24KeysPart2Item3 rfl))))

theorem case4SourceBlock24RowsPart3Item0 : case4RowOk ((24,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock24KeysPart3Item0 : decide (((24,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock24RowsPart3Item1 : case4RowOk ((24,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock24KeysPart3Item1 : decide (((24,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock24RowsPart3Item2 : case4RowOk ((24,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock24KeysPart3Item2 : decide (((24,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock24RowsPart3Item3 : case4RowOk ((24,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock24KeysPart3Item3 : decide (((24,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock24RowsPart3 : case4RowsForBlock24Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock24Part3, List.all_cons, List.all_nil, case4SourceBlock24RowsPart3Item0, case4SourceBlock24RowsPart3Item1, case4SourceBlock24RowsPart3Item2, case4SourceBlock24RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock24KeysPart3 :
    case4RowsForBlock24Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock24KeysPart3Item0 (case4BoolAndTrue case4SourceBlock24KeysPart3Item1 (case4BoolAndTrue case4SourceBlock24KeysPart3Item2 (case4BoolAndTrue case4SourceBlock24KeysPart3Item3 rfl))))

private theorem case4SourceBlock24RowsPart4Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry36.2) && ((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry37.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry62.2))) && ((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry63.2) && ((sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 24) case4BEntry69.2)))) = true := by decide +kernel

theorem case4SourceBlock24RowsPart4Item0 : case4RowOk ((24,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart4Item0_batch).1).1)
theorem case4SourceBlock24KeysPart4Item0 : decide (((24,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock24RowsPart4Item1 : case4RowOk ((24,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock24KeysPart4Item1 : decide (((24,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37 (by decide))

theorem case4SourceBlock24RowsPart4Item2 : case4RowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock24KeysPart4Item2 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock24RowsPart4Item3 : case4RowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart4Item0_batch).2).1)
theorem case4SourceBlock24KeysPart4Item3 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock24RowsPart4 : case4RowsForBlock24Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock24Part4, List.all_cons, List.all_nil, case4SourceBlock24RowsPart4Item0, case4SourceBlock24RowsPart4Item1, case4SourceBlock24RowsPart4Item2, case4SourceBlock24RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock24KeysPart4 :
    case4RowsForBlock24Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock24KeysPart4Item0 (case4BoolAndTrue case4SourceBlock24KeysPart4Item1 (case4BoolAndTrue case4SourceBlock24KeysPart4Item2 (case4BoolAndTrue case4SourceBlock24KeysPart4Item3 rfl))))

theorem case4SourceBlock24RowsPart5Item0 : case4RowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock24KeysPart5Item0 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock24RowsPart5Item1 : case4RowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock24RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock24KeysPart5Item1 : decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock24RowsPart5 : case4RowsForBlock24Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock24Part5, List.all_cons, List.all_nil, case4SourceBlock24RowsPart5Item0, case4SourceBlock24RowsPart5Item1, Bool.true_and]

theorem case4SourceBlock24KeysPart5 :
    case4RowsForBlock24Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock24KeysPart5Item0 (case4BoolAndTrue case4SourceBlock24KeysPart5Item1 rfl))

theorem case4SourceBlock24Rows :
    case4RangeCheck case4ActualBlockRowsOK 24 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock24.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock24RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock24RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock24RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock24RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock24RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock24RowsPart0 p hp

theorem case4SourceBlock24Keys :
    case4RangeCheck case4ActualBlockKeysOK 24 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock24.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock24KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock24KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock24KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock24KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock24KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock24KeysPart0 p hp


theorem case4SourceBlock25Enum :
    case4RangeCheck case4RowBlockCheck 25 1 = true :=
  case4BoundedRows_check 25 (by decide +kernel)

private theorem case4SourceBlock25RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry11.2)) && ((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry13.2)))) = true := by decide +kernel

theorem case4SourceBlock25RowsPart0Item0 : case4RowOk ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock25KeysPart0Item0 : decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock25RowsPart0Item1 : case4RowOk ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock25KeysPart0Item1 : decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock25RowsPart0Item2 : case4RowOk ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock25KeysPart0Item2 : decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock25RowsPart0Item3 : case4RowOk ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock25KeysPart0Item3 : decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock25RowsPart0 : case4RowsForBlock25Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock25Part0, List.all_cons, List.all_nil, case4SourceBlock25RowsPart0Item0, case4SourceBlock25RowsPart0Item1, case4SourceBlock25RowsPart0Item2, case4SourceBlock25RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock25KeysPart0 :
    case4RowsForBlock25Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock25KeysPart0Item0 (case4BoolAndTrue case4SourceBlock25KeysPart0Item1 (case4BoolAndTrue case4SourceBlock25KeysPart0Item2 (case4BoolAndTrue case4SourceBlock25KeysPart0Item3 rfl))))

theorem case4SourceBlock25RowsPart1Item0 : case4RowOk ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock25KeysPart1Item0 : decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock25RowsPart1Item1 : case4RowOk ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock25KeysPart1Item1 : decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock25RowsPart1Item2 : case4RowOk ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock25KeysPart1Item2 : decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock25RowsPart1Item3 : case4RowOk ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock25KeysPart1Item3 : decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock25RowsPart1 : case4RowsForBlock25Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock25Part1, List.all_cons, List.all_nil, case4SourceBlock25RowsPart1Item0, case4SourceBlock25RowsPart1Item1, case4SourceBlock25RowsPart1Item2, case4SourceBlock25RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock25KeysPart1 :
    case4RowsForBlock25Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock25KeysPart1Item0 (case4BoolAndTrue case4SourceBlock25KeysPart1Item1 (case4BoolAndTrue case4SourceBlock25KeysPart1Item2 (case4BoolAndTrue case4SourceBlock25KeysPart1Item3 rfl))))

private theorem case4SourceBlock25RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry20.2) && ((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry63.2))) && (((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry65.2)) && ((sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 25) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock25RowsPart2Item0 : case4RowOk ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart2Item0_batch).1).1)
theorem case4SourceBlock25KeysPart2Item0 : decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock25RowsPart2Item1 : case4RowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock25KeysPart2Item1 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock25RowsPart2Item2 : case4RowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock25KeysPart2Item2 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock25RowsPart2Item3 : case4RowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock25KeysPart2Item3 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock25RowsPart2 : case4RowsForBlock25Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock25Part2, List.all_cons, List.all_nil, case4SourceBlock25RowsPart2Item0, case4SourceBlock25RowsPart2Item1, case4SourceBlock25RowsPart2Item2, case4SourceBlock25RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock25KeysPart2 :
    case4RowsForBlock25Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock25KeysPart2Item0 (case4BoolAndTrue case4SourceBlock25KeysPart2Item1 (case4BoolAndTrue case4SourceBlock25KeysPart2Item2 (case4BoolAndTrue case4SourceBlock25KeysPart2Item3 rfl))))

theorem case4SourceBlock25RowsPart3Item0 : case4RowOk ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock25KeysPart3Item0 : decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock25RowsPart3Item1 : case4RowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock25KeysPart3Item1 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock25RowsPart3Item2 : case4RowOk ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock25RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock25KeysPart3Item2 : decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock25RowsPart3 : case4RowsForBlock25Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock25Part3, List.all_cons, List.all_nil, case4SourceBlock25RowsPart3Item0, case4SourceBlock25RowsPart3Item1, case4SourceBlock25RowsPart3Item2, Bool.true_and]

theorem case4SourceBlock25KeysPart3 :
    case4RowsForBlock25Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock25KeysPart3Item0 (case4BoolAndTrue case4SourceBlock25KeysPart3Item1 (case4BoolAndTrue case4SourceBlock25KeysPart3Item2 rfl)))

theorem case4SourceBlock25Rows :
    case4RangeCheck case4ActualBlockRowsOK 25 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock25.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock25RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock25RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock25RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock25RowsPart0 p hp

theorem case4SourceBlock25Keys :
    case4RangeCheck case4ActualBlockKeysOK 25 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock25.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock25KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock25KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock25KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock25KeysPart0 p hp


theorem case4SourceBlock26Enum :
    case4RangeCheck case4RowBlockCheck 26 1 = true :=
  case4BoundedRows_check 26 (by decide +kernel)

private theorem case4SourceBlock26RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry11.2))) && (((sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry65.2)))) = true := by decide +kernel

theorem case4SourceBlock26RowsPart0Item0 : case4RowOk ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock26KeysPart0Item0 : decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock26RowsPart0Item1 : case4RowOk ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock26KeysPart0Item1 : decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock26RowsPart0Item2 : case4RowOk ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock26KeysPart0Item2 : decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock26RowsPart0Item3 : case4RowOk ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock26KeysPart0Item3 : decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock26RowsPart0 : case4RowsForBlock26Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock26Part0, List.all_cons, List.all_nil, case4SourceBlock26RowsPart0Item0, case4SourceBlock26RowsPart0Item1, case4SourceBlock26RowsPart0Item2, case4SourceBlock26RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock26KeysPart0 :
    case4RowsForBlock26Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock26KeysPart0Item0 (case4BoolAndTrue case4SourceBlock26KeysPart0Item1 (case4BoolAndTrue case4SourceBlock26KeysPart0Item2 (case4BoolAndTrue case4SourceBlock26KeysPart0Item3 rfl))))

theorem case4SourceBlock26RowsPart1Item0 : case4RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock26KeysPart1Item0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock26RowsPart1Item1 : case4RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock26KeysPart1Item1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock26RowsPart1Item2 : case4RowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock26KeysPart1Item2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock26RowsPart1Item3 : case4RowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock26KeysPart1Item3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock26RowsPart1 : case4RowsForBlock26Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock26Part1, List.all_cons, List.all_nil, case4SourceBlock26RowsPart1Item0, case4SourceBlock26RowsPart1Item1, case4SourceBlock26RowsPart1Item2, case4SourceBlock26RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock26KeysPart1 :
    case4RowsForBlock26Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock26KeysPart1Item0 (case4BoolAndTrue case4SourceBlock26KeysPart1Item1 (case4BoolAndTrue case4SourceBlock26KeysPart1Item2 (case4BoolAndTrue case4SourceBlock26KeysPart1Item3 rfl))))

private theorem case4SourceBlock26RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry70.2) && ((sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 26) case4BEntry74.2)))) = true := by decide +kernel

theorem case4SourceBlock26RowsPart2Item0 : case4RowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart2Item0_batch).1).1)
theorem case4SourceBlock26KeysPart2Item0 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock26RowsPart2Item1 : case4RowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart2Item0_batch).1).2)
theorem case4SourceBlock26KeysPart2Item1 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock26RowsPart2Item2 : case4RowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart2Item0_batch).2).1)
theorem case4SourceBlock26KeysPart2Item2 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock26RowsPart2Item3 : case4RowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock26KeysPart2Item3 : decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock26RowsPart2 : case4RowsForBlock26Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock26Part2, List.all_cons, List.all_nil, case4SourceBlock26RowsPart2Item0, case4SourceBlock26RowsPart2Item1, case4SourceBlock26RowsPart2Item2, case4SourceBlock26RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock26KeysPart2 :
    case4RowsForBlock26Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock26KeysPart2Item0 (case4BoolAndTrue case4SourceBlock26KeysPart2Item1 (case4BoolAndTrue case4SourceBlock26KeysPart2Item2 (case4BoolAndTrue case4SourceBlock26KeysPart2Item3 rfl))))

theorem case4SourceBlock26RowsPart3Item0 : case4RowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock26RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock26KeysPart3Item0 : decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock26RowsPart3 : case4RowsForBlock26Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock26Part3, List.all_cons, List.all_nil, case4SourceBlock26RowsPart3Item0, Bool.true_and]

theorem case4SourceBlock26KeysPart3 :
    case4RowsForBlock26Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock26KeysPart3Item0 rfl)

theorem case4SourceBlock26Rows :
    case4RangeCheck case4ActualBlockRowsOK 26 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock26.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock26RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock26RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock26RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock26RowsPart0 p hp

theorem case4SourceBlock26Keys :
    case4RangeCheck case4ActualBlockKeysOK 26 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock26.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock26KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock26KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock26KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock26KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
