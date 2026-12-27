module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock35Enum :
    case7RangeCheck case7RowBlockCheck 35 1 = true :=
  case7BoundedRows_check 35 (by decide +kernel)

private theorem case7SourceBlock35RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock35RowsPart0Item0 : case7RowOk ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock35KeysPart0Item0 : decide (((35,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock35RowsPart0Item1 : case7RowOk ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock35KeysPart0Item1 : decide (((35,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock35RowsPart0Item2 : case7RowOk ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock35KeysPart0Item2 : decide (((35,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock35RowsPart0Item3 : case7RowOk ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock35KeysPart0Item3 : decide (((35,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock35RowsPart0 : case7RowsForBlock35Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock35Part0, List.all_cons, List.all_nil, case7SourceBlock35RowsPart0Item0, case7SourceBlock35RowsPart0Item1, case7SourceBlock35RowsPart0Item2, case7SourceBlock35RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock35KeysPart0 :
    case7RowsForBlock35Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock35KeysPart0Item0 (case7BoolAndTrue case7SourceBlock35KeysPart0Item1 (case7BoolAndTrue case7SourceBlock35KeysPart0Item2 (case7BoolAndTrue case7SourceBlock35KeysPart0Item3 rfl))))

theorem case7SourceBlock35RowsPart1Item0 : case7RowOk ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock35KeysPart1Item0 : decide (((35,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock35RowsPart1Item1 : case7RowOk ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock35KeysPart1Item1 : decide (((35,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock35RowsPart1Item2 : case7RowOk ((35,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock35KeysPart1Item2 : decide (((35,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock35RowsPart1Item3 : case7RowOk ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock35KeysPart1Item3 : decide (((35,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock35RowsPart1 : case7RowsForBlock35Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock35Part1, List.all_cons, List.all_nil, case7SourceBlock35RowsPart1Item0, case7SourceBlock35RowsPart1Item1, case7SourceBlock35RowsPart1Item2, case7SourceBlock35RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock35KeysPart1 :
    case7RowsForBlock35Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock35KeysPart1Item0 (case7BoolAndTrue case7SourceBlock35KeysPart1Item1 (case7BoolAndTrue case7SourceBlock35KeysPart1Item2 (case7BoolAndTrue case7SourceBlock35KeysPart1Item3 rfl))))

private theorem case7SourceBlock35RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry74.2)) && ((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry76.2))) && (((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry78.2)) && ((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry80.2)))) = true := by decide +kernel

theorem case7SourceBlock35RowsPart2Item0 : case7RowOk ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock35KeysPart2Item0 : decide (((35,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock35RowsPart2Item1 : case7RowOk ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock35KeysPart2Item1 : decide (((35,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock35RowsPart2Item2 : case7RowOk ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock35KeysPart2Item2 : decide (((35,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock35RowsPart2Item3 : case7RowOk ((35,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock35KeysPart2Item3 : decide (((35,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock35RowsPart2 : case7RowsForBlock35Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock35Part2, List.all_cons, List.all_nil, case7SourceBlock35RowsPart2Item0, case7SourceBlock35RowsPart2Item1, case7SourceBlock35RowsPart2Item2, case7SourceBlock35RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock35KeysPart2 :
    case7RowsForBlock35Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock35KeysPart2Item0 (case7BoolAndTrue case7SourceBlock35KeysPart2Item1 (case7BoolAndTrue case7SourceBlock35KeysPart2Item2 (case7BoolAndTrue case7SourceBlock35KeysPart2Item3 rfl))))

theorem case7SourceBlock35RowsPart3Item0 : case7RowOk ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock35KeysPart3Item0 : decide (((35,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock35RowsPart3Item1 : case7RowOk ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock35KeysPart3Item1 : decide (((35,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock35RowsPart3Item2 : case7RowOk ((35,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock35KeysPart3Item2 : decide (((35,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock35RowsPart3Item3 : case7RowOk ((35,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock35KeysPart3Item3 : decide (((35,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock35RowsPart3 : case7RowsForBlock35Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock35Part3, List.all_cons, List.all_nil, case7SourceBlock35RowsPart3Item0, case7SourceBlock35RowsPart3Item1, case7SourceBlock35RowsPart3Item2, case7SourceBlock35RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock35KeysPart3 :
    case7RowsForBlock35Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock35KeysPart3Item0 (case7BoolAndTrue case7SourceBlock35KeysPart3Item1 (case7BoolAndTrue case7SourceBlock35KeysPart3Item2 (case7BoolAndTrue case7SourceBlock35KeysPart3Item3 rfl))))

private theorem case7SourceBlock35RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry86.2) && ((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry93.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry94.2))) && (((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry103.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry95.2)) && ((sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry105.2) && (sparseRow (case7LookupBlock case7BlockCache 35) case7BEntry123.2)))) = true := by decide +kernel

theorem case7SourceBlock35RowsPart4Item0 : case7RowOk ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart4Item0_batch).1).1)
theorem case7SourceBlock35KeysPart4Item0 : decide (((35,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock35RowsPart4Item1 : case7RowOk ((35,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock35KeysPart4Item1 : decide (((35,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock35RowsPart4Item2 : case7RowOk ((35,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock35KeysPart4Item2 : decide (((35,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock35RowsPart4Item3 : case7RowOk ((35,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock35KeysPart4Item3 : decide (((35,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry103 case7BEntryMem103 (by decide))

theorem case7SourceBlock35RowsPart4 : case7RowsForBlock35Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock35Part4, List.all_cons, List.all_nil, case7SourceBlock35RowsPart4Item0, case7SourceBlock35RowsPart4Item1, case7SourceBlock35RowsPart4Item2, case7SourceBlock35RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock35KeysPart4 :
    case7RowsForBlock35Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock35KeysPart4Item0 (case7BoolAndTrue case7SourceBlock35KeysPart4Item1 (case7BoolAndTrue case7SourceBlock35KeysPart4Item2 (case7BoolAndTrue case7SourceBlock35KeysPart4Item3 rfl))))

theorem case7SourceBlock35RowsPart5Item0 : case7RowOk ((35,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock35KeysPart5Item0 : decide (((35,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock35RowsPart5Item1 : case7RowOk ((35,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock35KeysPart5Item1 : decide (((35,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry105 case7BEntryMem105 (by decide))

theorem case7SourceBlock35RowsPart5Item2 : case7RowOk ((35,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((35,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock35RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock35KeysPart5Item2 : decide (((35,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((35,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry123 case7BEntryMem123 (by decide))

theorem case7SourceBlock35RowsPart5 : case7RowsForBlock35Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock35Part5, List.all_cons, List.all_nil, case7SourceBlock35RowsPart5Item0, case7SourceBlock35RowsPart5Item1, case7SourceBlock35RowsPart5Item2, Bool.true_and]

theorem case7SourceBlock35KeysPart5 :
    case7RowsForBlock35Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((35,⟨1,1,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock35KeysPart5Item0 (case7BoolAndTrue case7SourceBlock35KeysPart5Item1 (case7BoolAndTrue case7SourceBlock35KeysPart5Item2 rfl)))

theorem case7SourceBlock35Rows :
    case7RangeCheck case7ActualBlockRowsOK 35 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock35.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock35 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock35RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock35RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock35RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock35RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock35RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock35RowsPart0 p hp

theorem case7SourceBlock35Keys :
    case7RangeCheck case7ActualBlockKeysOK 35 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock35.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock35 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock35KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock35KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock35KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock35KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock35KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock35KeysPart0 p hp


theorem case7SourceBlock36Enum :
    case7RangeCheck case7RowBlockCheck 36 1 = true :=
  case7BoundedRows_check 36 (by decide +kernel)

private theorem case7SourceBlock36RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry11.2)) && ((sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry12.2) && (sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry13.2)))) = true := by decide +kernel

theorem case7SourceBlock36RowsPart0Item0 : case7RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock36KeysPart0Item0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock36RowsPart0Item1 : case7RowOk ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock36KeysPart0Item1 : decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock36RowsPart0Item2 : case7RowOk ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock36KeysPart0Item2 : decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock36RowsPart0Item3 : case7RowOk ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock36KeysPart0Item3 : decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock36RowsPart0 : case7RowsForBlock36Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock36Part0, List.all_cons, List.all_nil, case7SourceBlock36RowsPart0Item0, case7SourceBlock36RowsPart0Item1, case7SourceBlock36RowsPart0Item2, case7SourceBlock36RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock36KeysPart0 :
    case7RowsForBlock36Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock36KeysPart0Item0 (case7BoolAndTrue case7SourceBlock36KeysPart0Item1 (case7BoolAndTrue case7SourceBlock36KeysPart0Item2 (case7BoolAndTrue case7SourceBlock36KeysPart0Item3 rfl))))

theorem case7SourceBlock36RowsPart1Item0 : case7RowOk ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock36KeysPart1Item0 : decide (((36,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock36RowsPart1Item1 : case7RowOk ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock36KeysPart1Item1 : decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock36RowsPart1Item2 : case7RowOk ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock36KeysPart1Item2 : decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock36RowsPart1Item3 : case7RowOk ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock36KeysPart1Item3 : decide (((36,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock36RowsPart1 : case7RowsForBlock36Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock36Part1, List.all_cons, List.all_nil, case7SourceBlock36RowsPart1Item0, case7SourceBlock36RowsPart1Item1, case7SourceBlock36RowsPart1Item2, case7SourceBlock36RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock36KeysPart1 :
    case7RowsForBlock36Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock36KeysPart1Item0 (case7BoolAndTrue case7SourceBlock36KeysPart1Item1 (case7BoolAndTrue case7SourceBlock36KeysPart1Item2 (case7BoolAndTrue case7SourceBlock36KeysPart1Item3 rfl))))

private theorem case7SourceBlock36RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry20.2) && ((sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 36) case7BEntry65.2))) = true := by decide +kernel

theorem case7SourceBlock36RowsPart2Item0 : case7RowOk ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock36RowsPart2Item0_batch).1)
theorem case7SourceBlock36KeysPart2Item0 : decide (((36,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock36RowsPart2Item1 : case7RowOk ((36,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart2Item0_batch).2).1)
theorem case7SourceBlock36KeysPart2Item1 : decide (((36,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock36RowsPart2Item2 : case7RowOk ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock36RowsPart2Item0_batch).2).2)
theorem case7SourceBlock36KeysPart2Item2 : decide (((36,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock36RowsPart2 : case7RowsForBlock36Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock36Part2, List.all_cons, List.all_nil, case7SourceBlock36RowsPart2Item0, case7SourceBlock36RowsPart2Item1, case7SourceBlock36RowsPart2Item2, Bool.true_and]

theorem case7SourceBlock36KeysPart2 :
    case7RowsForBlock36Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((36,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock36KeysPart2Item0 (case7BoolAndTrue case7SourceBlock36KeysPart2Item1 (case7BoolAndTrue case7SourceBlock36KeysPart2Item2 rfl)))

theorem case7SourceBlock36Rows :
    case7RangeCheck case7ActualBlockRowsOK 36 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock36.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock36 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock36RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock36RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock36RowsPart0 p hp

theorem case7SourceBlock36Keys :
    case7RangeCheck case7ActualBlockKeysOK 36 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock36.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock36 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock36KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock36KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock36KeysPart0 p hp


theorem case7SourceBlock37Enum :
    case7RangeCheck case7RowBlockCheck 37 1 = true :=
  case7BoundedRows_check 37 (by decide +kernel)

private theorem case7SourceBlock37RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 37) case7BEntry0.2) && ((sparseRow (case7LookupBlock case7BlockCache 37) case7BEntry1.2) && (sparseRow (case7LookupBlock case7BlockCache 37) case7BEntry2.2))) && ((sparseRow (case7LookupBlock case7BlockCache 37) case7BEntry11.2) && ((sparseRow (case7LookupBlock case7BlockCache 37) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 37) case7BEntry66.2)))) = true := by decide +kernel

theorem case7SourceBlock37RowsPart0Item0 : case7RowOk ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock37RowsPart0Item0_batch).1).1)
theorem case7SourceBlock37KeysPart0Item0 : decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock37RowsPart0Item1 : case7RowOk ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock37RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock37KeysPart0Item1 : decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock37RowsPart0Item2 : case7RowOk ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock37RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock37KeysPart0Item2 : decide (((37,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock37RowsPart0Item3 : case7RowOk ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock37RowsPart0Item0_batch).2).1)
theorem case7SourceBlock37KeysPart0Item3 : decide (((37,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock37RowsPart0 : case7RowsForBlock37Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock37Part0, List.all_cons, List.all_nil, case7SourceBlock37RowsPart0Item0, case7SourceBlock37RowsPart0Item1, case7SourceBlock37RowsPart0Item2, case7SourceBlock37RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock37KeysPart0 :
    case7RowsForBlock37Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((37,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((37,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock37KeysPart0Item0 (case7BoolAndTrue case7SourceBlock37KeysPart0Item1 (case7BoolAndTrue case7SourceBlock37KeysPart0Item2 (case7BoolAndTrue case7SourceBlock37KeysPart0Item3 rfl))))

theorem case7SourceBlock37RowsPart1Item0 : case7RowOk ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock37RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock37KeysPart1Item0 : decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock37RowsPart1Item1 : case7RowOk ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock37RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock37KeysPart1Item1 : decide (((37,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock37RowsPart1 : case7RowsForBlock37Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock37Part1, List.all_cons, List.all_nil, case7SourceBlock37RowsPart1Item0, case7SourceBlock37RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock37KeysPart1 :
    case7RowsForBlock37Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((37,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock37KeysPart1Item0 (case7BoolAndTrue case7SourceBlock37KeysPart1Item1 rfl))

theorem case7SourceBlock37Rows :
    case7RangeCheck case7ActualBlockRowsOK 37 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock37.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock37 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock37RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock37RowsPart0 p hp

theorem case7SourceBlock37Keys :
    case7RangeCheck case7ActualBlockKeysOK 37 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock37.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock37 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock37KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock37KeysPart0 p hp


theorem case7SourceBlock38Enum :
    case7RangeCheck case7RowBlockCheck 38 1 = true :=
  case7BoundedRows_check 38 (by decide +kernel)

private theorem case7SourceBlock38RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 38) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 38) case7BEntry65.2)) && ((sparseRow (case7LookupBlock case7BlockCache 38) case7BEntry66.2) && ((sparseRow (case7LookupBlock case7BlockCache 38) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 38) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock38RowsPart0Item0 : case7RowOk ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock38RowsPart0Item0_batch).1).1)
theorem case7SourceBlock38KeysPart0Item0 : decide (((38,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock38RowsPart0Item1 : case7RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock38RowsPart0Item0_batch).1).2)
theorem case7SourceBlock38KeysPart0Item1 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock38RowsPart0Item2 : case7RowOk ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock38RowsPart0Item0_batch).2).1)
theorem case7SourceBlock38KeysPart0Item2 : decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock38RowsPart0Item3 : case7RowOk ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock38RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock38KeysPart0Item3 : decide (((38,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock38RowsPart0 : case7RowsForBlock38Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock38Part0, List.all_cons, List.all_nil, case7SourceBlock38RowsPart0Item0, case7SourceBlock38RowsPart0Item1, case7SourceBlock38RowsPart0Item2, case7SourceBlock38RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock38KeysPart0 :
    case7RowsForBlock38Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((38,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock38KeysPart0Item0 (case7BoolAndTrue case7SourceBlock38KeysPart0Item1 (case7BoolAndTrue case7SourceBlock38KeysPart0Item2 (case7BoolAndTrue case7SourceBlock38KeysPart0Item3 rfl))))

theorem case7SourceBlock38RowsPart1Item0 : case7RowOk ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock38RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock38KeysPart1Item0 : decide (((38,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock38RowsPart1 : case7RowsForBlock38Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock38Part1, List.all_cons, List.all_nil, case7SourceBlock38RowsPart1Item0, Bool.true_and]

theorem case7SourceBlock38KeysPart1 :
    case7RowsForBlock38Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((38,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock38KeysPart1Item0 rfl)

theorem case7SourceBlock38Rows :
    case7RangeCheck case7ActualBlockRowsOK 38 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock38.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock38 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock38RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock38RowsPart0 p hp

theorem case7SourceBlock38Keys :
    case7RangeCheck case7ActualBlockKeysOK 38 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock38.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock38 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock38KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock38KeysPart0 p hp


theorem case7SourceBlock39Enum :
    case7RangeCheck case7RowBlockCheck 39 1 = true :=
  case7BoundedRows_check 39 (by decide +kernel)

private theorem case7SourceBlock39RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 39) case7BEntry65.2) && ((sparseRow (case7LookupBlock case7BlockCache 39) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 39) case7BEntry67.2))) && ((sparseRow (case7LookupBlock case7BlockCache 39) case7BEntry68.2) && ((sparseRow (case7LookupBlock case7BlockCache 39) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 39) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock39RowsPart0Item0 : case7RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock39RowsPart0Item0_batch).1).1)
theorem case7SourceBlock39KeysPart0Item0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock39RowsPart0Item1 : case7RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock39RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock39KeysPart0Item1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock39RowsPart0Item2 : case7RowOk ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock39RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock39KeysPart0Item2 : decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock39RowsPart0Item3 : case7RowOk ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock39RowsPart0Item0_batch).2).1)
theorem case7SourceBlock39KeysPart0Item3 : decide (((39,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock39RowsPart0 : case7RowsForBlock39Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock39Part0, List.all_cons, List.all_nil, case7SourceBlock39RowsPart0Item0, case7SourceBlock39RowsPart0Item1, case7SourceBlock39RowsPart0Item2, case7SourceBlock39RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock39KeysPart0 :
    case7RowsForBlock39Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock39KeysPart0Item0 (case7BoolAndTrue case7SourceBlock39KeysPart0Item1 (case7BoolAndTrue case7SourceBlock39KeysPart0Item2 (case7BoolAndTrue case7SourceBlock39KeysPart0Item3 rfl))))

theorem case7SourceBlock39RowsPart1Item0 : case7RowOk ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock39RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock39KeysPart1Item0 : decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock39RowsPart1Item1 : case7RowOk ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock39RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock39KeysPart1Item1 : decide (((39,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock39RowsPart1 : case7RowsForBlock39Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock39Part1, List.all_cons, List.all_nil, case7SourceBlock39RowsPart1Item0, case7SourceBlock39RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock39KeysPart1 :
    case7RowsForBlock39Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock39KeysPart1Item0 (case7BoolAndTrue case7SourceBlock39KeysPart1Item1 rfl))

theorem case7SourceBlock39Rows :
    case7RangeCheck case7ActualBlockRowsOK 39 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock39.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock39 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock39RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock39RowsPart0 p hp

theorem case7SourceBlock39Keys :
    case7RangeCheck case7ActualBlockKeysOK 39 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock39.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock39 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock39KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock39KeysPart0 p hp


theorem case7SourceBlock40Enum :
    case7RangeCheck case7RowBlockCheck 40 1 = true :=
  case7BoundedRows_check 40 (by decide +kernel)

private theorem case7SourceBlock40RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry74.2)))) = true := by decide +kernel

theorem case7SourceBlock40RowsPart0Item0 : case7RowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock40KeysPart0Item0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock40RowsPart0Item1 : case7RowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock40KeysPart0Item1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock40RowsPart0Item2 : case7RowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock40KeysPart0Item2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock40RowsPart0Item3 : case7RowOk ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock40KeysPart0Item3 : decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock40RowsPart0 : case7RowsForBlock40Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock40Part0, List.all_cons, List.all_nil, case7SourceBlock40RowsPart0Item0, case7SourceBlock40RowsPart0Item1, case7SourceBlock40RowsPart0Item2, case7SourceBlock40RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock40KeysPart0 :
    case7RowsForBlock40Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock40KeysPart0Item0 (case7BoolAndTrue case7SourceBlock40KeysPart0Item1 (case7BoolAndTrue case7SourceBlock40KeysPart0Item2 (case7BoolAndTrue case7SourceBlock40KeysPart0Item3 rfl))))

theorem case7SourceBlock40RowsPart1Item0 : case7RowOk ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock40KeysPart1Item0 : decide (((40,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock40RowsPart1Item1 : case7RowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock40KeysPart1Item1 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock40RowsPart1Item2 : case7RowOk ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock40KeysPart1Item2 : decide (((40,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock40RowsPart1Item3 : case7RowOk ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock40RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock40KeysPart1Item3 : decide (((40,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock40RowsPart1 : case7RowsForBlock40Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock40Part1, List.all_cons, List.all_nil, case7SourceBlock40RowsPart1Item0, case7SourceBlock40RowsPart1Item1, case7SourceBlock40RowsPart1Item2, case7SourceBlock40RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock40KeysPart1 :
    case7RowsForBlock40Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock40KeysPart1Item0 (case7BoolAndTrue case7SourceBlock40KeysPart1Item1 (case7BoolAndTrue case7SourceBlock40KeysPart1Item2 (case7BoolAndTrue case7SourceBlock40KeysPart1Item3 rfl))))

private theorem case7SourceBlock40RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 40) case7BEntry86.2)) = true := by decide +kernel

theorem case7SourceBlock40RowsPart2Item0 : case7RowOk ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock40RowsPart2Item0_batch).1)
theorem case7SourceBlock40KeysPart2Item0 : decide (((40,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock40RowsPart2Item1 : case7RowOk ((40,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((40,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock40RowsPart2Item0_batch).2)
theorem case7SourceBlock40KeysPart2Item1 : decide (((40,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((40,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock40RowsPart2 : case7RowsForBlock40Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock40Part2, List.all_cons, List.all_nil, case7SourceBlock40RowsPart2Item0, case7SourceBlock40RowsPart2Item1, Bool.true_and]

theorem case7SourceBlock40KeysPart2 :
    case7RowsForBlock40Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((40,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock40KeysPart2Item0 (case7BoolAndTrue case7SourceBlock40KeysPart2Item1 rfl))

theorem case7SourceBlock40Rows :
    case7RangeCheck case7ActualBlockRowsOK 40 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock40.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock40 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock40RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock40RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock40RowsPart0 p hp

theorem case7SourceBlock40Keys :
    case7RangeCheck case7ActualBlockKeysOK 40 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock40.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock40 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock40KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock40KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock40KeysPart0 p hp


theorem case7SourceBlock41Enum :
    case7RangeCheck case7RowBlockCheck 41 1 = true :=
  case7BoundedRows_check 41 (by decide +kernel)

private theorem case7SourceBlock41RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock41RowsPart0Item0 : case7RowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock41KeysPart0Item0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock41RowsPart0Item1 : case7RowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock41KeysPart0Item1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock41RowsPart0Item2 : case7RowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock41KeysPart0Item2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock41RowsPart0Item3 : case7RowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock41KeysPart0Item3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock41RowsPart0 : case7RowsForBlock41Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock41Part0, List.all_cons, List.all_nil, case7SourceBlock41RowsPart0Item0, case7SourceBlock41RowsPart0Item1, case7SourceBlock41RowsPart0Item2, case7SourceBlock41RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock41KeysPart0 :
    case7RowsForBlock41Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock41KeysPart0Item0 (case7BoolAndTrue case7SourceBlock41KeysPart0Item1 (case7BoolAndTrue case7SourceBlock41KeysPart0Item2 (case7BoolAndTrue case7SourceBlock41KeysPart0Item3 rfl))))

theorem case7SourceBlock41RowsPart1Item0 : case7RowOk ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock41KeysPart1Item0 : decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock41RowsPart1Item1 : case7RowOk ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock41KeysPart1Item1 : decide (((41,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock41RowsPart1Item2 : case7RowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock41KeysPart1Item2 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock41RowsPart1Item3 : case7RowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock41KeysPart1Item3 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock41RowsPart1 : case7RowsForBlock41Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock41Part1, List.all_cons, List.all_nil, case7SourceBlock41RowsPart1Item0, case7SourceBlock41RowsPart1Item1, case7SourceBlock41RowsPart1Item2, case7SourceBlock41RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock41KeysPart1 :
    case7RowsForBlock41Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock41KeysPart1Item0 (case7BoolAndTrue case7SourceBlock41KeysPart1Item1 (case7BoolAndTrue case7SourceBlock41KeysPart1Item2 (case7BoolAndTrue case7SourceBlock41KeysPart1Item3 rfl))))

private theorem case7SourceBlock41RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry75.2)) && ((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry78.2))) && (((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry93.2)) && ((sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 41) case7BEntry95.2)))) = true := by decide +kernel

theorem case7SourceBlock41RowsPart2Item0 : case7RowOk ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock41KeysPart2Item0 : decide (((41,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock41RowsPart2Item1 : case7RowOk ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock41KeysPart2Item1 : decide (((41,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock41RowsPart2Item2 : case7RowOk ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock41KeysPart2Item2 : decide (((41,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock41RowsPart2Item3 : case7RowOk ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock41KeysPart2Item3 : decide (((41,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock41RowsPart2 : case7RowsForBlock41Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock41Part2, List.all_cons, List.all_nil, case7SourceBlock41RowsPart2Item0, case7SourceBlock41RowsPart2Item1, case7SourceBlock41RowsPart2Item2, case7SourceBlock41RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock41KeysPart2 :
    case7RowsForBlock41Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock41KeysPart2Item0 (case7BoolAndTrue case7SourceBlock41KeysPart2Item1 (case7BoolAndTrue case7SourceBlock41KeysPart2Item2 (case7BoolAndTrue case7SourceBlock41KeysPart2Item3 rfl))))

theorem case7SourceBlock41RowsPart3Item0 : case7RowOk ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock41KeysPart3Item0 : decide (((41,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock41RowsPart3Item1 : case7RowOk ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock41KeysPart3Item1 : decide (((41,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock41RowsPart3Item2 : case7RowOk ((41,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock41KeysPart3Item2 : decide (((41,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock41RowsPart3Item3 : case7RowOk ((41,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((41,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock41RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock41KeysPart3Item3 : decide (((41,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((41,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock41RowsPart3 : case7RowsForBlock41Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock41Part3, List.all_cons, List.all_nil, case7SourceBlock41RowsPart3Item0, case7SourceBlock41RowsPart3Item1, case7SourceBlock41RowsPart3Item2, case7SourceBlock41RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock41KeysPart3 :
    case7RowsForBlock41Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((41,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock41KeysPart3Item0 (case7BoolAndTrue case7SourceBlock41KeysPart3Item1 (case7BoolAndTrue case7SourceBlock41KeysPart3Item2 (case7BoolAndTrue case7SourceBlock41KeysPart3Item3 rfl))))

theorem case7SourceBlock41Rows :
    case7RangeCheck case7ActualBlockRowsOK 41 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock41.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock41 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock41RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock41RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock41RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock41RowsPart0 p hp

theorem case7SourceBlock41Keys :
    case7RangeCheck case7ActualBlockKeysOK 41 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock41.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock41 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock41KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock41KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock41KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock41KeysPart0 p hp


theorem case7SourceBlock42Enum :
    case7RangeCheck case7RowBlockCheck 42 1 = true :=
  case7BoundedRows_check 42 (by decide +kernel)

private theorem case7SourceBlock42RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 42) case7BEntry0.2) && ((sparseRow (case7LookupBlock case7BlockCache 42) case7BEntry1.2) && (sparseRow (case7LookupBlock case7BlockCache 42) case7BEntry2.2))) && ((sparseRow (case7LookupBlock case7BlockCache 42) case7BEntry3.2) && ((sparseRow (case7LookupBlock case7BlockCache 42) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 42) case7BEntry12.2)))) = true := by decide +kernel

theorem case7SourceBlock42RowsPart0Item0 : case7RowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock42RowsPart0Item0_batch).1).1)
theorem case7SourceBlock42KeysPart0Item0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock42RowsPart0Item1 : case7RowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock42RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock42KeysPart0Item1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock42RowsPart0Item2 : case7RowOk ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock42RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock42KeysPart0Item2 : decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock42RowsPart0Item3 : case7RowOk ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock42RowsPart0Item0_batch).2).1)
theorem case7SourceBlock42KeysPart0Item3 : decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock42RowsPart0 : case7RowsForBlock42Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock42Part0, List.all_cons, List.all_nil, case7SourceBlock42RowsPart0Item0, case7SourceBlock42RowsPart0Item1, case7SourceBlock42RowsPart0Item2, case7SourceBlock42RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock42KeysPart0 :
    case7RowsForBlock42Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock42KeysPart0Item0 (case7BoolAndTrue case7SourceBlock42KeysPart0Item1 (case7BoolAndTrue case7SourceBlock42KeysPart0Item2 (case7BoolAndTrue case7SourceBlock42KeysPart0Item3 rfl))))

theorem case7SourceBlock42RowsPart1Item0 : case7RowOk ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock42RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock42KeysPart1Item0 : decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock42RowsPart1Item1 : case7RowOk ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock42RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock42KeysPart1Item1 : decide (((42,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock42RowsPart1 : case7RowsForBlock42Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock42Part1, List.all_cons, List.all_nil, case7SourceBlock42RowsPart1Item0, case7SourceBlock42RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock42KeysPart1 :
    case7RowsForBlock42Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock42KeysPart1Item0 (case7BoolAndTrue case7SourceBlock42KeysPart1Item1 rfl))

theorem case7SourceBlock42Rows :
    case7RangeCheck case7ActualBlockRowsOK 42 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock42.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock42 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock42RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock42RowsPart0 p hp

theorem case7SourceBlock42Keys :
    case7RangeCheck case7ActualBlockKeysOK 42 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock42.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock42 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock42KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock42KeysPart0 p hp


theorem case7SourceBlock43Enum :
    case7RangeCheck case7RowBlockCheck 43 1 = true :=
  case7BoundedRows_check 43 (by decide +kernel)

private theorem case7SourceBlock43RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 43) case7BEntry0.2) && ((sparseRow (case7LookupBlock case7BlockCache 43) case7BEntry1.2) && (sparseRow (case7LookupBlock case7BlockCache 43) case7BEntry65.2))) = true := by decide +kernel

theorem case7SourceBlock43RowsPart0Item0 : case7RowOk ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock43RowsPart0Item0_batch).1)
theorem case7SourceBlock43KeysPart0Item0 : decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock43RowsPart0Item1 : case7RowOk ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock43RowsPart0Item0_batch).2).1)
theorem case7SourceBlock43KeysPart0Item1 : decide (((43,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock43RowsPart0Item2 : case7RowOk ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock43RowsPart0Item0_batch).2).2)
theorem case7SourceBlock43KeysPart0Item2 : decide (((43,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock43RowsPart0 : case7RowsForBlock43Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock43Part0, List.all_cons, List.all_nil, case7SourceBlock43RowsPart0Item0, case7SourceBlock43RowsPart0Item1, case7SourceBlock43RowsPart0Item2, Bool.true_and]

theorem case7SourceBlock43KeysPart0 :
    case7RowsForBlock43Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((43,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((43,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock43KeysPart0Item0 (case7BoolAndTrue case7SourceBlock43KeysPart0Item1 (case7BoolAndTrue case7SourceBlock43KeysPart0Item2 rfl)))

theorem case7SourceBlock43Rows :
    case7RangeCheck case7ActualBlockRowsOK 43 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock43.all case7RowOk) = true
  exact case7SourceBlock43RowsPart0

theorem case7SourceBlock43Keys :
    case7RangeCheck case7ActualBlockKeysOK 43 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock43.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock43KeysPart0


theorem case7SourceBlock44Enum :
    case7RangeCheck case7RowBlockCheck 44 1 = true :=
  case7BoundedRows_check 44 (by decide +kernel)

private theorem case7SourceBlock44RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 44) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 44) case7BEntry66.2)) = true := by decide +kernel

theorem case7SourceBlock44RowsPart0Item0 : case7RowOk ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock44RowsPart0Item0_batch).1)
theorem case7SourceBlock44KeysPart0Item0 : decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock44RowsPart0Item1 : case7RowOk ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock44RowsPart0Item0_batch).2)
theorem case7SourceBlock44KeysPart0Item1 : decide (((44,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock44RowsPart0 : case7RowsForBlock44Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock44Part0, List.all_cons, List.all_nil, case7SourceBlock44RowsPart0Item0, case7SourceBlock44RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock44KeysPart0 :
    case7RowsForBlock44Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((44,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock44KeysPart0Item0 (case7BoolAndTrue case7SourceBlock44KeysPart0Item1 rfl))

theorem case7SourceBlock44Rows :
    case7RangeCheck case7ActualBlockRowsOK 44 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock44.all case7RowOk) = true
  exact case7SourceBlock44RowsPart0

theorem case7SourceBlock44Keys :
    case7RangeCheck case7ActualBlockKeysOK 44 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock44.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock44KeysPart0


theorem case7SourceBlock45Enum :
    case7RangeCheck case7RowBlockCheck 45 1 = true :=
  case7BoundedRows_check 45 (by decide +kernel)

private theorem case7SourceBlock45RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 45) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 45) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 45) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 45) case7BEntry72.2))) = true := by decide +kernel

theorem case7SourceBlock45RowsPart0Item0 : case7RowOk ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock45RowsPart0Item0_batch).1).1)
theorem case7SourceBlock45KeysPart0Item0 : decide (((45,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock45RowsPart0Item1 : case7RowOk ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock45RowsPart0Item0_batch).1).2)
theorem case7SourceBlock45KeysPart0Item1 : decide (((45,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock45RowsPart0Item2 : case7RowOk ((45,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((45,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock45RowsPart0Item0_batch).2).1)
theorem case7SourceBlock45KeysPart0Item2 : decide (((45,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((45,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock45RowsPart0Item3 : case7RowOk ((45,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((45,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock45RowsPart0Item0_batch).2).2)
theorem case7SourceBlock45KeysPart0Item3 : decide (((45,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((45,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock45RowsPart0 : case7RowsForBlock45Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock45Part0, List.all_cons, List.all_nil, case7SourceBlock45RowsPart0Item0, case7SourceBlock45RowsPart0Item1, case7SourceBlock45RowsPart0Item2, case7SourceBlock45RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock45KeysPart0 :
    case7RowsForBlock45Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((45,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((45,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((45,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((45,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock45KeysPart0Item0 (case7BoolAndTrue case7SourceBlock45KeysPart0Item1 (case7BoolAndTrue case7SourceBlock45KeysPart0Item2 (case7BoolAndTrue case7SourceBlock45KeysPart0Item3 rfl))))

theorem case7SourceBlock45Rows :
    case7RangeCheck case7ActualBlockRowsOK 45 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock45.all case7RowOk) = true
  exact case7SourceBlock45RowsPart0

theorem case7SourceBlock45Keys :
    case7RangeCheck case7ActualBlockKeysOK 45 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock45.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock45KeysPart0


theorem case7SourceBlock46Enum :
    case7RangeCheck case7RowBlockCheck 46 1 = true :=
  case7BoundedRows_check 46 (by decide +kernel)

private theorem case7SourceBlock46RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 46) case7BEntry65.2) && ((sparseRow (case7LookupBlock case7BlockCache 46) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 46) case7BEntry67.2))) && ((sparseRow (case7LookupBlock case7BlockCache 46) case7BEntry68.2) && ((sparseRow (case7LookupBlock case7BlockCache 46) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 46) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock46RowsPart0Item0 : case7RowOk ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock46RowsPart0Item0_batch).1).1)
theorem case7SourceBlock46KeysPart0Item0 : decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock46RowsPart0Item1 : case7RowOk ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock46RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock46KeysPart0Item1 : decide (((46,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock46RowsPart0Item2 : case7RowOk ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock46RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock46KeysPart0Item2 : decide (((46,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock46RowsPart0Item3 : case7RowOk ((46,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((46,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock46RowsPart0Item0_batch).2).1)
theorem case7SourceBlock46KeysPart0Item3 : decide (((46,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((46,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock46RowsPart0 : case7RowsForBlock46Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock46Part0, List.all_cons, List.all_nil, case7SourceBlock46RowsPart0Item0, case7SourceBlock46RowsPart0Item1, case7SourceBlock46RowsPart0Item2, case7SourceBlock46RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock46KeysPart0 :
    case7RowsForBlock46Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock46KeysPart0Item0 (case7BoolAndTrue case7SourceBlock46KeysPart0Item1 (case7BoolAndTrue case7SourceBlock46KeysPart0Item2 (case7BoolAndTrue case7SourceBlock46KeysPart0Item3 rfl))))

theorem case7SourceBlock46RowsPart1Item0 : case7RowOk ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock46RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock46KeysPart1Item0 : decide (((46,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock46RowsPart1Item1 : case7RowOk ((46,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((46,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock46RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock46KeysPart1Item1 : decide (((46,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((46,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock46RowsPart1 : case7RowsForBlock46Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock46Part1, List.all_cons, List.all_nil, case7SourceBlock46RowsPart1Item0, case7SourceBlock46RowsPart1Item1, Bool.true_and]

theorem case7SourceBlock46KeysPart1 :
    case7RowsForBlock46Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((46,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock46KeysPart1Item0 (case7BoolAndTrue case7SourceBlock46KeysPart1Item1 rfl))

theorem case7SourceBlock46Rows :
    case7RangeCheck case7ActualBlockRowsOK 46 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock46.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock46 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock46RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock46RowsPart0 p hp

theorem case7SourceBlock46Keys :
    case7RangeCheck case7ActualBlockKeysOK 46 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock46.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock46 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock46KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock46KeysPart0 p hp


theorem case7SourceBlock47Enum :
    case7RangeCheck case7RowBlockCheck 47 1 = true :=
  case7BoundedRows_check 47 (by decide +kernel)

private theorem case7SourceBlock47RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry74.2)))) = true := by decide +kernel

theorem case7SourceBlock47RowsPart0Item0 : case7RowOk ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock47KeysPart0Item0 : decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock47RowsPart0Item1 : case7RowOk ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock47KeysPart0Item1 : decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock47RowsPart0Item2 : case7RowOk ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock47KeysPart0Item2 : decide (((47,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock47RowsPart0Item3 : case7RowOk ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock47KeysPart0Item3 : decide (((47,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock47RowsPart0 : case7RowsForBlock47Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock47Part0, List.all_cons, List.all_nil, case7SourceBlock47RowsPart0Item0, case7SourceBlock47RowsPart0Item1, case7SourceBlock47RowsPart0Item2, case7SourceBlock47RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock47KeysPart0 :
    case7RowsForBlock47Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock47KeysPart0Item0 (case7BoolAndTrue case7SourceBlock47KeysPart0Item1 (case7BoolAndTrue case7SourceBlock47KeysPart0Item2 (case7BoolAndTrue case7SourceBlock47KeysPart0Item3 rfl))))

theorem case7SourceBlock47RowsPart1Item0 : case7RowOk ((47,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock47KeysPart1Item0 : decide (((47,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock47RowsPart1Item1 : case7RowOk ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock47KeysPart1Item1 : decide (((47,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock47RowsPart1Item2 : case7RowOk ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock47KeysPart1Item2 : decide (((47,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock47RowsPart1Item3 : case7RowOk ((47,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock47KeysPart1Item3 : decide (((47,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock47RowsPart1 : case7RowsForBlock47Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock47Part1, List.all_cons, List.all_nil, case7SourceBlock47RowsPart1Item0, case7SourceBlock47RowsPart1Item1, case7SourceBlock47RowsPart1Item2, case7SourceBlock47RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock47KeysPart1 :
    case7RowsForBlock47Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock47KeysPart1Item0 (case7BoolAndTrue case7SourceBlock47KeysPart1Item1 (case7BoolAndTrue case7SourceBlock47KeysPart1Item2 (case7BoolAndTrue case7SourceBlock47KeysPart1Item3 rfl))))

private theorem case7SourceBlock47RowsPart2Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry77.2) && ((sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 47) case7BEntry93.2))) = true := by decide +kernel

theorem case7SourceBlock47RowsPart2Item0 : case7RowOk ((47,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock47RowsPart2Item0_batch).1)
theorem case7SourceBlock47KeysPart2Item0 : decide (((47,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock47RowsPart2Item1 : case7RowOk ((47,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart2Item0_batch).2).1)
theorem case7SourceBlock47KeysPart2Item1 : decide (((47,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock47RowsPart2Item2 : case7RowOk ((47,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((47,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock47RowsPart2Item0_batch).2).2)
theorem case7SourceBlock47KeysPart2Item2 : decide (((47,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((47,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock47RowsPart2 : case7RowsForBlock47Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock47Part2, List.all_cons, List.all_nil, case7SourceBlock47RowsPart2Item0, case7SourceBlock47RowsPart2Item1, case7SourceBlock47RowsPart2Item2, Bool.true_and]

theorem case7SourceBlock47KeysPart2 :
    case7RowsForBlock47Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((47,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock47KeysPart2Item0 (case7BoolAndTrue case7SourceBlock47KeysPart2Item1 (case7BoolAndTrue case7SourceBlock47KeysPart2Item2 rfl)))

theorem case7SourceBlock47Rows :
    case7RangeCheck case7ActualBlockRowsOK 47 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock47.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock47 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock47RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock47RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock47RowsPart0 p hp

theorem case7SourceBlock47Keys :
    case7RangeCheck case7ActualBlockKeysOK 47 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock47.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock47 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock47KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock47KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock47KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
