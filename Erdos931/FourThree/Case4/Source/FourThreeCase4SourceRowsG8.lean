module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock11Enum :
    case4RangeCheck case4RowBlockCheck 11 1 = true :=
  case4BoundedRows_check 11 (by decide +kernel)

private theorem case4SourceBlock11RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry80.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart0Item0 : case4RowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart0Item0 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock11RowsPart0Item1 : case4RowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart0Item1 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock11RowsPart0Item2 : case4RowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart0Item2 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock11RowsPart0Item3 : case4RowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart0Item3 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock11RowsPart0 : case4RowsForBlock11Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part0, List.all_cons, List.all_nil, case4SourceBlock11RowsPart0Item0, case4SourceBlock11RowsPart0Item1, case4SourceBlock11RowsPart0Item2, case4SourceBlock11RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart0 :
    case4RowsForBlock11Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart0Item0 (case4BoolAndTrue case4SourceBlock11KeysPart0Item1 (case4BoolAndTrue case4SourceBlock11KeysPart0Item2 (case4BoolAndTrue case4SourceBlock11KeysPart0Item3 rfl))))

theorem case4SourceBlock11RowsPart1Item0 : case4RowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart1Item0 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock11RowsPart1Item1 : case4RowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart1Item1 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock11RowsPart1Item2 : case4RowOk ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart1Item2 : decide (((11,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock11RowsPart1Item3 : case4RowOk ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart1Item3 : decide (((11,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock11RowsPart1 : case4RowsForBlock11Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part1, List.all_cons, List.all_nil, case4SourceBlock11RowsPart1Item0, case4SourceBlock11RowsPart1Item1, case4SourceBlock11RowsPart1Item2, case4SourceBlock11RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart1 :
    case4RowsForBlock11Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart1Item0 (case4BoolAndTrue case4SourceBlock11KeysPart1Item1 (case4BoolAndTrue case4SourceBlock11KeysPart1Item2 (case4BoolAndTrue case4SourceBlock11KeysPart1Item3 rfl))))

private theorem case4SourceBlock11RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry86.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry95.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry107.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry69.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry73.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart2Item0 : case4RowOk ((11,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart2Item0 : decide (((11,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock11RowsPart2Item1 : case4RowOk ((11,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart2Item1 : decide (((11,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry95 case4BEntryMem95 (by decide))

theorem case4SourceBlock11RowsPart2Item2 : case4RowOk ((11,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry107 case4BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart2Item2 : decide (((11,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry107 case4BEntryMem107 (by decide))

theorem case4SourceBlock11RowsPart2Item3 : case4RowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart2Item3 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock11RowsPart2 : case4RowsForBlock11Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part2, List.all_cons, List.all_nil, case4SourceBlock11RowsPart2Item0, case4SourceBlock11RowsPart2Item1, case4SourceBlock11RowsPart2Item2, case4SourceBlock11RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart2 :
    case4RowsForBlock11Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart2Item0 (case4BoolAndTrue case4SourceBlock11KeysPart2Item1 (case4BoolAndTrue case4SourceBlock11KeysPart2Item2 (case4BoolAndTrue case4SourceBlock11KeysPart2Item3 rfl))))

theorem case4SourceBlock11RowsPart3Item0 : case4RowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart3Item0 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock11RowsPart3Item1 : case4RowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart3Item1 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock11RowsPart3Item2 : case4RowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart3Item2 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock11RowsPart3Item3 : case4RowOk ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart3Item3 : decide (((11,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock11RowsPart3 : case4RowsForBlock11Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part3, List.all_cons, List.all_nil, case4SourceBlock11RowsPart3Item0, case4SourceBlock11RowsPart3Item1, case4SourceBlock11RowsPart3Item2, case4SourceBlock11RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart3 :
    case4RowsForBlock11Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart3Item0 (case4BoolAndTrue case4SourceBlock11KeysPart3Item1 (case4BoolAndTrue case4SourceBlock11KeysPart3Item2 (case4BoolAndTrue case4SourceBlock11KeysPart3Item3 rfl))))

private theorem case4SourceBlock11RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry87.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry96.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry108.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry75.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry82.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart4Item0 : case4RowOk ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart4Item0 : decide (((11,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock11RowsPart4Item1 : case4RowOk ((11,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart4Item1 : decide (((11,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock11RowsPart4Item2 : case4RowOk ((11,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart4Item2 : decide (((11,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry96 case4BEntryMem96 (by decide))

theorem case4SourceBlock11RowsPart4Item3 : case4RowOk ((11,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry108 case4BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart4Item3 : decide (((11,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry108 case4BEntryMem108 (by decide))

theorem case4SourceBlock11RowsPart4 : case4RowsForBlock11Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part4, List.all_cons, List.all_nil, case4SourceBlock11RowsPart4Item0, case4SourceBlock11RowsPart4Item1, case4SourceBlock11RowsPart4Item2, case4SourceBlock11RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart4 :
    case4RowsForBlock11Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart4Item0 (case4BoolAndTrue case4SourceBlock11KeysPart4Item1 (case4BoolAndTrue case4SourceBlock11KeysPart4Item2 (case4BoolAndTrue case4SourceBlock11KeysPart4Item3 rfl))))

theorem case4SourceBlock11RowsPart5Item0 : case4RowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart5Item0 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock11RowsPart5Item1 : case4RowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart5Item1 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock11RowsPart5Item2 : case4RowOk ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart5Item2 : decide (((11,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock11RowsPart5Item3 : case4RowOk ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart5Item3 : decide (((11,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock11RowsPart5 : case4RowsForBlock11Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part5, List.all_cons, List.all_nil, case4SourceBlock11RowsPart5Item0, case4SourceBlock11RowsPart5Item1, case4SourceBlock11RowsPart5Item2, case4SourceBlock11RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart5 :
    case4RowsForBlock11Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart5Item0 (case4BoolAndTrue case4SourceBlock11KeysPart5Item1 (case4BoolAndTrue case4SourceBlock11KeysPart5Item2 (case4BoolAndTrue case4SourceBlock11KeysPart5Item3 rfl))))

private theorem case4SourceBlock11RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry88.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry97.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry109.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry77.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry89.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry98.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry110.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart6Item0 : case4RowOk ((11,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart6Item0 : decide (((11,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock11RowsPart6Item1 : case4RowOk ((11,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart6Item1 : decide (((11,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry97 case4BEntryMem97 (by decide))

theorem case4SourceBlock11RowsPart6Item2 : case4RowOk ((11,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry109 case4BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart6Item2 : decide (((11,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry109 case4BEntryMem109 (by decide))

theorem case4SourceBlock11RowsPart6Item3 : case4RowOk ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart6Item3 : decide (((11,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock11RowsPart6 : case4RowsForBlock11Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part6, List.all_cons, List.all_nil, case4SourceBlock11RowsPart6Item0, case4SourceBlock11RowsPart6Item1, case4SourceBlock11RowsPart6Item2, case4SourceBlock11RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart6 :
    case4RowsForBlock11Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart6Item0 (case4BoolAndTrue case4SourceBlock11KeysPart6Item1 (case4BoolAndTrue case4SourceBlock11KeysPart6Item2 (case4BoolAndTrue case4SourceBlock11KeysPart6Item3 rfl))))

theorem case4SourceBlock11RowsPart7Item0 : case4RowOk ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart7Item0 : decide (((11,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock11RowsPart7Item1 : case4RowOk ((11,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart7Item1 : decide (((11,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock11RowsPart7Item2 : case4RowOk ((11,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart7Item2 : decide (((11,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry98 case4BEntryMem98 (by decide))

theorem case4SourceBlock11RowsPart7Item3 : case4RowOk ((11,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry110 case4BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart7Item3 : decide (((11,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry110 case4BEntryMem110 (by decide))

theorem case4SourceBlock11RowsPart7 : case4RowsForBlock11Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part7, List.all_cons, List.all_nil, case4SourceBlock11RowsPart7Item0, case4SourceBlock11RowsPart7Item1, case4SourceBlock11RowsPart7Item2, case4SourceBlock11RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart7 :
    case4RowsForBlock11Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart7Item0 (case4BoolAndTrue case4SourceBlock11KeysPart7Item1 (case4BoolAndTrue case4SourceBlock11KeysPart7Item2 (case4BoolAndTrue case4SourceBlock11KeysPart7Item3 rfl))))

private theorem case4SourceBlock11RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry90.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry99.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry111.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry112.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry92.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry101.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart8Item0 : case4RowOk ((11,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart8Item0 : decide (((11,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock11RowsPart8Item1 : case4RowOk ((11,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart8Item1 : decide (((11,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry99 case4BEntryMem99 (by decide))

theorem case4SourceBlock11RowsPart8Item2 : case4RowOk ((11,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry111 case4BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart8Item2 : decide (((11,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry111 case4BEntryMem111 (by decide))

theorem case4SourceBlock11RowsPart8Item3 : case4RowOk ((11,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry112 case4BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart8Item3 : decide (((11,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry112 case4BEntryMem112 (by decide))

theorem case4SourceBlock11RowsPart8 : case4RowsForBlock11Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part8, List.all_cons, List.all_nil, case4SourceBlock11RowsPart8Item0, case4SourceBlock11RowsPart8Item1, case4SourceBlock11RowsPart8Item2, case4SourceBlock11RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart8 :
    case4RowsForBlock11Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart8Item0 (case4BoolAndTrue case4SourceBlock11KeysPart8Item1 (case4BoolAndTrue case4SourceBlock11KeysPart8Item2 (case4BoolAndTrue case4SourceBlock11KeysPart8Item3 rfl))))

theorem case4SourceBlock11RowsPart9Item0 : case4RowOk ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart9Item0 : decide (((11,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock11RowsPart9Item1 : case4RowOk ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart9Item1 : decide (((11,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock11RowsPart9Item2 : case4RowOk ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart9Item2 : decide (((11,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock11RowsPart9Item3 : case4RowOk ((11,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart9Item3 : decide (((11,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock11RowsPart9 : case4RowsForBlock11Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part9, List.all_cons, List.all_nil, case4SourceBlock11RowsPart9Item0, case4SourceBlock11RowsPart9Item1, case4SourceBlock11RowsPart9Item2, case4SourceBlock11RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart9 :
    case4RowsForBlock11Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart9Item0 (case4BoolAndTrue case4SourceBlock11KeysPart9Item1 (case4BoolAndTrue case4SourceBlock11KeysPart9Item2 (case4BoolAndTrue case4SourceBlock11KeysPart9Item3 rfl))))

private theorem case4SourceBlock11RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry113.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry114.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry130.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry102.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry103.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry115.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry116.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry132.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart10Item0 : case4RowOk ((11,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart10Item0 : decide (((11,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry113 case4BEntryMem113 (by decide))

theorem case4SourceBlock11RowsPart10Item1 : case4RowOk ((11,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart10Item1 : decide (((11,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry114 case4BEntryMem114 (by decide))

theorem case4SourceBlock11RowsPart10Item2 : case4RowOk ((11,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry130 case4BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart10Item2 : decide (((11,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey) case4BEntry130 case4BEntryMem130 (by decide))

theorem case4SourceBlock11RowsPart10Item3 : case4RowOk ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart10Item3 : decide (((11,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock11RowsPart10 : case4RowsForBlock11Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part10, List.all_cons, List.all_nil, case4SourceBlock11RowsPart10Item0, case4SourceBlock11RowsPart10Item1, case4SourceBlock11RowsPart10Item2, case4SourceBlock11RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart10 :
    case4RowsForBlock11Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart10Item0 (case4BoolAndTrue case4SourceBlock11KeysPart10Item1 (case4BoolAndTrue case4SourceBlock11KeysPart10Item2 (case4BoolAndTrue case4SourceBlock11KeysPart10Item3 rfl))))

theorem case4SourceBlock11RowsPart11Item0 : case4RowOk ((11,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart11Item0 : decide (((11,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock11RowsPart11Item1 : case4RowOk ((11,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart11Item1 : decide (((11,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry115 case4BEntryMem115 (by decide))

theorem case4SourceBlock11RowsPart11Item2 : case4RowOk ((11,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart11Item2 : decide (((11,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry116 case4BEntryMem116 (by decide))

theorem case4SourceBlock11RowsPart11Item3 : case4RowOk ((11,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry132 case4BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart11Item3 : decide (((11,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey) case4BEntry132 case4BEntryMem132 (by decide))

theorem case4SourceBlock11RowsPart11 : case4RowsForBlock11Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part11, List.all_cons, List.all_nil, case4SourceBlock11RowsPart11Item0, case4SourceBlock11RowsPart11Item1, case4SourceBlock11RowsPart11Item2, case4SourceBlock11RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart11 :
    case4RowsForBlock11Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart11Item0 (case4BoolAndTrue case4SourceBlock11KeysPart11Item1 (case4BoolAndTrue case4SourceBlock11KeysPart11Item2 (case4BoolAndTrue case4SourceBlock11KeysPart11Item3 rfl))))

private theorem case4SourceBlock11RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry117.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry118.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry134.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry136.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry119.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry138.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry139.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry141.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart12Item0 : case4RowOk ((11,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart12Item0 : decide (((11,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry117 case4BEntryMem117 (by decide))

theorem case4SourceBlock11RowsPart12Item1 : case4RowOk ((11,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart12Item1 : decide (((11,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry118 case4BEntryMem118 (by decide))

theorem case4SourceBlock11RowsPart12Item2 : case4RowOk ((11,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry134 case4BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart12Item2 : decide (((11,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey) case4BEntry134 case4BEntryMem134 (by decide))

theorem case4SourceBlock11RowsPart12Item3 : case4RowOk ((11,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry136 case4BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart12Item3 : decide (((11,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey) case4BEntry136 case4BEntryMem136 (by decide))

theorem case4SourceBlock11RowsPart12 : case4RowsForBlock11Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part12, List.all_cons, List.all_nil, case4SourceBlock11RowsPart12Item0, case4SourceBlock11RowsPart12Item1, case4SourceBlock11RowsPart12Item2, case4SourceBlock11RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart12 :
    case4RowsForBlock11Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart12Item0 (case4BoolAndTrue case4SourceBlock11KeysPart12Item1 (case4BoolAndTrue case4SourceBlock11KeysPart12Item2 (case4BoolAndTrue case4SourceBlock11KeysPart12Item3 rfl))))

theorem case4SourceBlock11RowsPart13Item0 : case4RowOk ((11,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart13Item0 : decide (((11,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry119 case4BEntryMem119 (by decide))

theorem case4SourceBlock11RowsPart13Item1 : case4RowOk ((11,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry138 case4BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart13Item1 : decide (((11,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey) case4BEntry138 case4BEntryMem138 (by decide))

theorem case4SourceBlock11RowsPart13Item2 : case4RowOk ((11,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry139 case4BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart13Item2 : decide (((11,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey) case4BEntry139 case4BEntryMem139 (by decide))

theorem case4SourceBlock11RowsPart13Item3 : case4RowOk ((11,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry141 case4BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart13Item3 : decide (((11,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey) case4BEntry141 case4BEntryMem141 (by decide))

theorem case4SourceBlock11RowsPart13 : case4RowsForBlock11Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part13, List.all_cons, List.all_nil, case4SourceBlock11RowsPart13Item0, case4SourceBlock11RowsPart13Item1, case4SourceBlock11RowsPart13Item2, case4SourceBlock11RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart13 :
    case4RowsForBlock11Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,1,3,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart13Item0 (case4BoolAndTrue case4SourceBlock11KeysPart13Item1 (case4BoolAndTrue case4SourceBlock11KeysPart13Item2 (case4BoolAndTrue case4SourceBlock11KeysPart13Item3 rfl))))

private theorem case4SourceBlock11RowsPart14Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry78.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry79.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry84.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry93.2))) && (((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry104.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry85.2)) && ((sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry94.2) && (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry105.2)))) = true := by decide +kernel

theorem case4SourceBlock11RowsPart14Item0 : case4RowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).1).1).1)
theorem case4SourceBlock11KeysPart14Item0 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock11RowsPart14Item1 : case4RowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).1).1).2)
theorem case4SourceBlock11KeysPart14Item1 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock11RowsPart14Item2 : case4RowOk ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).1).2).1)
theorem case4SourceBlock11KeysPart14Item2 : decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock11RowsPart14Item3 : case4RowOk ((11,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).1).2).2)
theorem case4SourceBlock11KeysPart14Item3 : decide (((11,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93 (by decide))

theorem case4SourceBlock11RowsPart14 : case4RowsForBlock11Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part14, List.all_cons, List.all_nil, case4SourceBlock11RowsPart14Item0, case4SourceBlock11RowsPart14Item1, case4SourceBlock11RowsPart14Item2, case4SourceBlock11RowsPart14Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart14 :
    case4RowsForBlock11Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart14Item0 (case4BoolAndTrue case4SourceBlock11KeysPart14Item1 (case4BoolAndTrue case4SourceBlock11KeysPart14Item2 (case4BoolAndTrue case4SourceBlock11KeysPart14Item3 rfl))))

theorem case4SourceBlock11RowsPart15Item0 : case4RowOk ((11,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).2).1).1)
theorem case4SourceBlock11KeysPart15Item0 : decide (((11,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry104 case4BEntryMem104 (by decide))

theorem case4SourceBlock11RowsPart15Item1 : case4RowOk ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).2).1).2)
theorem case4SourceBlock11KeysPart15Item1 : decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock11RowsPart15Item2 : case4RowOk ((11,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).2).2).1)
theorem case4SourceBlock11KeysPart15Item2 : decide (((11,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94 (by decide))

theorem case4SourceBlock11RowsPart15Item3 : case4RowOk ((11,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock11RowsPart14Item0_batch).2).2).2)
theorem case4SourceBlock11KeysPart15Item3 : decide (((11,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry105 case4BEntryMem105 (by decide))

theorem case4SourceBlock11RowsPart15 : case4RowsForBlock11Part15.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part15, List.all_cons, List.all_nil, case4SourceBlock11RowsPart15Item0, case4SourceBlock11RowsPart15Item1, case4SourceBlock11RowsPart15Item2, case4SourceBlock11RowsPart15Item3, Bool.true_and]

theorem case4SourceBlock11KeysPart15 :
    case4RowsForBlock11Part15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart15Item0 (case4BoolAndTrue case4SourceBlock11KeysPart15Item1 (case4BoolAndTrue case4SourceBlock11KeysPart15Item2 (case4BoolAndTrue case4SourceBlock11KeysPart15Item3 rfl))))

private theorem case4SourceBlock11RowsPart16Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 11) case4BEntry106.2) = true := by decide +kernel

theorem case4SourceBlock11RowsPart16Item0 : case4RowOk ((11,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((11,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106
    (by decide) (sparseRow_zero case4SourceBlock11RowsPart16Item0_batch)
theorem case4SourceBlock11KeysPart16Item0 : decide (((11,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((11,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry106 case4BEntryMem106 (by decide))

theorem case4SourceBlock11RowsPart16 : case4RowsForBlock11Part16.all case4RowOk = true := by
  simp only [case4RowsForBlock11Part16, List.all_cons, List.all_nil, case4SourceBlock11RowsPart16Item0, Bool.true_and]

theorem case4SourceBlock11KeysPart16 :
    case4RowsForBlock11Part16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock11KeysPart16Item0 rfl)

theorem case4SourceBlock11Rows :
    case4RangeCheck case4ActualBlockRowsOK 11 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock11.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock11RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock11RowsPart0 p hp

theorem case4SourceBlock11Keys :
    case4RangeCheck case4ActualBlockKeysOK 11 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock11KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock11KeysPart0 p hp


theorem case4SourceBlock12Enum :
    case4RangeCheck case4RowBlockCheck 12 1 = true :=
  case4BoundedRows_check 12 (by decide +kernel)

private theorem case4SourceBlock12RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry7.2)))) = true := by decide +kernel

theorem case4SourceBlock12RowsPart0Item0 : case4RowOk ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock12KeysPart0Item0 : decide (((12,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock12RowsPart0Item1 : case4RowOk ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock12KeysPart0Item1 : decide (((12,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock12RowsPart0Item2 : case4RowOk ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock12KeysPart0Item2 : decide (((12,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock12RowsPart0Item3 : case4RowOk ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock12KeysPart0Item3 : decide (((12,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock12RowsPart0 : case4RowsForBlock12Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part0, List.all_cons, List.all_nil, case4SourceBlock12RowsPart0Item0, case4SourceBlock12RowsPart0Item1, case4SourceBlock12RowsPart0Item2, case4SourceBlock12RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart0 :
    case4RowsForBlock12Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart0Item0 (case4BoolAndTrue case4SourceBlock12KeysPart0Item1 (case4BoolAndTrue case4SourceBlock12KeysPart0Item2 (case4BoolAndTrue case4SourceBlock12KeysPart0Item3 rfl))))

theorem case4SourceBlock12RowsPart1Item0 : case4RowOk ((12,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock12KeysPart1Item0 : decide (((12,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock12RowsPart1Item1 : case4RowOk ((12,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock12KeysPart1Item1 : decide (((12,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock12RowsPart1Item2 : case4RowOk ((12,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock12KeysPart1Item2 : decide (((12,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock12RowsPart1Item3 : case4RowOk ((12,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock12KeysPart1Item3 : decide (((12,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7 (by decide))

theorem case4SourceBlock12RowsPart1 : case4RowsForBlock12Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part1, List.all_cons, List.all_nil, case4SourceBlock12RowsPart1Item0, case4SourceBlock12RowsPart1Item1, case4SourceBlock12RowsPart1Item2, case4SourceBlock12RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart1 :
    case4RowsForBlock12Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart1Item0 (case4BoolAndTrue case4SourceBlock12KeysPart1Item1 (case4BoolAndTrue case4SourceBlock12KeysPart1Item2 (case4BoolAndTrue case4SourceBlock12KeysPart1Item3 rfl))))

private theorem case4SourceBlock12RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry8.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry11.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry13.2))) && (((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry14.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry15.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry16.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry17.2)))) = true := by decide +kernel

theorem case4SourceBlock12RowsPart2Item0 : case4RowOk ((12,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock12KeysPart2Item0 : decide (((12,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8 (by decide))

theorem case4SourceBlock12RowsPart2Item1 : case4RowOk ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock12KeysPart2Item1 : decide (((12,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock12RowsPart2Item2 : case4RowOk ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock12KeysPart2Item2 : decide (((12,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock12RowsPart2Item3 : case4RowOk ((12,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock12KeysPart2Item3 : decide (((12,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock12RowsPart2 : case4RowsForBlock12Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part2, List.all_cons, List.all_nil, case4SourceBlock12RowsPart2Item0, case4SourceBlock12RowsPart2Item1, case4SourceBlock12RowsPart2Item2, case4SourceBlock12RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart2 :
    case4RowsForBlock12Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart2Item0 (case4BoolAndTrue case4SourceBlock12KeysPart2Item1 (case4BoolAndTrue case4SourceBlock12KeysPart2Item2 (case4BoolAndTrue case4SourceBlock12KeysPart2Item3 rfl))))

theorem case4SourceBlock12RowsPart3Item0 : case4RowOk ((12,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock12KeysPart3Item0 : decide (((12,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock12RowsPart3Item1 : case4RowOk ((12,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock12KeysPart3Item1 : decide (((12,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock12RowsPart3Item2 : case4RowOk ((12,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock12KeysPart3Item2 : decide (((12,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16 (by decide))

theorem case4SourceBlock12RowsPart3Item3 : case4RowOk ((12,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock12KeysPart3Item3 : decide (((12,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17 (by decide))

theorem case4SourceBlock12RowsPart3 : case4RowsForBlock12Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part3, List.all_cons, List.all_nil, case4SourceBlock12RowsPart3Item0, case4SourceBlock12RowsPart3Item1, case4SourceBlock12RowsPart3Item2, case4SourceBlock12RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart3 :
    case4RowsForBlock12Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart3Item0 (case4BoolAndTrue case4SourceBlock12KeysPart3Item1 (case4BoolAndTrue case4SourceBlock12KeysPart3Item2 (case4BoolAndTrue case4SourceBlock12KeysPart3Item3 rfl))))

private theorem case4SourceBlock12RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry21.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry23.2))) && (((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry24.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry27.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry28.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry29.2)))) = true := by decide +kernel

theorem case4SourceBlock12RowsPart4Item0 : case4RowOk ((12,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock12KeysPart4Item0 : decide (((12,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock12RowsPart4Item1 : case4RowOk ((12,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock12KeysPart4Item1 : decide (((12,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock12RowsPart4Item2 : case4RowOk ((12,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock12KeysPart4Item2 : decide (((12,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock12RowsPart4Item3 : case4RowOk ((12,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock12KeysPart4Item3 : decide (((12,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23 (by decide))

theorem case4SourceBlock12RowsPart4 : case4RowsForBlock12Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part4, List.all_cons, List.all_nil, case4SourceBlock12RowsPart4Item0, case4SourceBlock12RowsPart4Item1, case4SourceBlock12RowsPart4Item2, case4SourceBlock12RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart4 :
    case4RowsForBlock12Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart4Item0 (case4BoolAndTrue case4SourceBlock12KeysPart4Item1 (case4BoolAndTrue case4SourceBlock12KeysPart4Item2 (case4BoolAndTrue case4SourceBlock12KeysPart4Item3 rfl))))

theorem case4SourceBlock12RowsPart5Item0 : case4RowOk ((12,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock12KeysPart5Item0 : decide (((12,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24 (by decide))

theorem case4SourceBlock12RowsPart5Item1 : case4RowOk ((12,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock12KeysPart5Item1 : decide (((12,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock12RowsPart5Item2 : case4RowOk ((12,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock12KeysPart5Item2 : decide (((12,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28 (by decide))

theorem case4SourceBlock12RowsPart5Item3 : case4RowOk ((12,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock12KeysPart5Item3 : decide (((12,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29 (by decide))

theorem case4SourceBlock12RowsPart5 : case4RowsForBlock12Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part5, List.all_cons, List.all_nil, case4SourceBlock12RowsPart5Item0, case4SourceBlock12RowsPart5Item1, case4SourceBlock12RowsPart5Item2, case4SourceBlock12RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart5 :
    case4RowsForBlock12Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart5Item0 (case4BoolAndTrue case4SourceBlock12KeysPart5Item1 (case4BoolAndTrue case4SourceBlock12KeysPart5Item2 (case4BoolAndTrue case4SourceBlock12KeysPart5Item3 rfl))))

private theorem case4SourceBlock12RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry32.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry36.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry37.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry38.2))) && (((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry39.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry42.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry43.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry49.2)))) = true := by decide +kernel

theorem case4SourceBlock12RowsPart6Item0 : case4RowOk ((12,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock12KeysPart6Item0 : decide (((12,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32 (by decide))

theorem case4SourceBlock12RowsPart6Item1 : case4RowOk ((12,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock12KeysPart6Item1 : decide (((12,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock12RowsPart6Item2 : case4RowOk ((12,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock12KeysPart6Item2 : decide (((12,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37 (by decide))

theorem case4SourceBlock12RowsPart6Item3 : case4RowOk ((12,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock12KeysPart6Item3 : decide (((12,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38 (by decide))

theorem case4SourceBlock12RowsPart6 : case4RowsForBlock12Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part6, List.all_cons, List.all_nil, case4SourceBlock12RowsPart6Item0, case4SourceBlock12RowsPart6Item1, case4SourceBlock12RowsPart6Item2, case4SourceBlock12RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart6 :
    case4RowsForBlock12Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart6Item0 (case4BoolAndTrue case4SourceBlock12KeysPart6Item1 (case4BoolAndTrue case4SourceBlock12KeysPart6Item2 (case4BoolAndTrue case4SourceBlock12KeysPart6Item3 rfl))))

theorem case4SourceBlock12RowsPart7Item0 : case4RowOk ((12,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry39 case4BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock12KeysPart7Item0 : decide (((12,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry39 case4BEntryMem39 (by decide))

theorem case4SourceBlock12RowsPart7Item1 : case4RowOk ((12,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock12KeysPart7Item1 : decide (((12,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42 (by decide))

theorem case4SourceBlock12RowsPart7Item2 : case4RowOk ((12,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry43 case4BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock12KeysPart7Item2 : decide (((12,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry43 case4BEntryMem43 (by decide))

theorem case4SourceBlock12RowsPart7Item3 : case4RowOk ((12,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock12KeysPart7Item3 : decide (((12,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49 (by decide))

theorem case4SourceBlock12RowsPart7 : case4RowsForBlock12Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part7, List.all_cons, List.all_nil, case4SourceBlock12RowsPart7Item0, case4SourceBlock12RowsPart7Item1, case4SourceBlock12RowsPart7Item2, case4SourceBlock12RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart7 :
    case4RowsForBlock12Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart7Item0 (case4BoolAndTrue case4SourceBlock12KeysPart7Item1 (case4BoolAndTrue case4SourceBlock12KeysPart7Item2 (case4BoolAndTrue case4SourceBlock12KeysPart7Item3 rfl))))

private theorem case4SourceBlock12RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry50.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry64.2))) && (((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock12RowsPart8Item0 : case4RowOk ((12,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock12KeysPart8Item0 : decide (((12,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50 (by decide))

theorem case4SourceBlock12RowsPart8Item1 : case4RowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock12KeysPart8Item1 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock12RowsPart8Item2 : case4RowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock12KeysPart8Item2 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock12RowsPart8Item3 : case4RowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock12KeysPart8Item3 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock12RowsPart8 : case4RowsForBlock12Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part8, List.all_cons, List.all_nil, case4SourceBlock12RowsPart8Item0, case4SourceBlock12RowsPart8Item1, case4SourceBlock12RowsPart8Item2, case4SourceBlock12RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart8 :
    case4RowsForBlock12Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart8Item0 (case4BoolAndTrue case4SourceBlock12KeysPart8Item1 (case4BoolAndTrue case4SourceBlock12KeysPart8Item2 (case4BoolAndTrue case4SourceBlock12KeysPart8Item3 rfl))))

theorem case4SourceBlock12RowsPart9Item0 : case4RowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock12KeysPart9Item0 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock12RowsPart9Item1 : case4RowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock12KeysPart9Item1 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock12RowsPart9Item2 : case4RowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock12KeysPart9Item2 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock12RowsPart9Item3 : case4RowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock12RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock12KeysPart9Item3 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock12RowsPart9 : case4RowsForBlock12Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part9, List.all_cons, List.all_nil, case4SourceBlock12RowsPart9Item0, case4SourceBlock12RowsPart9Item1, case4SourceBlock12RowsPart9Item2, case4SourceBlock12RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock12KeysPart9 :
    case4RowsForBlock12Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart9Item0 (case4BoolAndTrue case4SourceBlock12KeysPart9Item1 (case4BoolAndTrue case4SourceBlock12KeysPart9Item2 (case4BoolAndTrue case4SourceBlock12KeysPart9Item3 rfl))))

private theorem case4SourceBlock12RowsPart10Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 12) case4BEntry74.2)) = true := by decide +kernel

theorem case4SourceBlock12RowsPart10Item0 : case4RowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock12RowsPart10Item0_batch).1)
theorem case4SourceBlock12KeysPart10Item0 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock12RowsPart10Item1 : case4RowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock12RowsPart10Item0_batch).2)
theorem case4SourceBlock12KeysPart10Item1 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock12RowsPart10 : case4RowsForBlock12Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock12Part10, List.all_cons, List.all_nil, case4SourceBlock12RowsPart10Item0, case4SourceBlock12RowsPart10Item1, Bool.true_and]

theorem case4SourceBlock12KeysPart10 :
    case4RowsForBlock12Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock12KeysPart10Item0 (case4BoolAndTrue case4SourceBlock12KeysPart10Item1 rfl))

theorem case4SourceBlock12Rows :
    case4RangeCheck case4ActualBlockRowsOK 12 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock12.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock12RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock12RowsPart0 p hp

theorem case4SourceBlock12Keys :
    case4RangeCheck case4ActualBlockKeysOK 12 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock12KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock12KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
