module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock75Enum :
    case7RangeCheck case7RowBlockCheck 75 1 = true :=
  case7BoundedRows_check 75 (by decide +kernel)

private theorem case7SourceBlock75RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry171.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry173.2)))) = true := by decide +kernel

theorem case7SourceBlock75RowsPart0Item0 : case7RowOk ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock75KeysPart0Item0 : decide (((75,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock75RowsPart0Item1 : case7RowOk ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock75KeysPart0Item1 : decide (((75,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock75RowsPart0Item2 : case7RowOk ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock75KeysPart0Item2 : decide (((75,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock75RowsPart0Item3 : case7RowOk ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock75KeysPart0Item3 : decide (((75,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock75RowsPart0 : case7RowsForBlock75Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part0, List.all_cons, List.all_nil, case7SourceBlock75RowsPart0Item0, case7SourceBlock75RowsPart0Item1, case7SourceBlock75RowsPart0Item2, case7SourceBlock75RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart0 :
    case7RowsForBlock75Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart0Item0 (case7BoolAndTrue case7SourceBlock75KeysPart0Item1 (case7BoolAndTrue case7SourceBlock75KeysPart0Item2 (case7BoolAndTrue case7SourceBlock75KeysPart0Item3 rfl))))

theorem case7SourceBlock75RowsPart1Item0 : case7RowOk ((75,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock75KeysPart1Item0 : decide (((75,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock75RowsPart1Item1 : case7RowOk ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock75KeysPart1Item1 : decide (((75,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock75RowsPart1Item2 : case7RowOk ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock75KeysPart1Item2 : decide (((75,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock75RowsPart1Item3 : case7RowOk ((75,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock75KeysPart1Item3 : decide (((75,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock75RowsPart1 : case7RowsForBlock75Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part1, List.all_cons, List.all_nil, case7SourceBlock75RowsPart1Item0, case7SourceBlock75RowsPart1Item1, case7SourceBlock75RowsPart1Item2, case7SourceBlock75RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart1 :
    case7RowsForBlock75Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart1Item0 (case7BoolAndTrue case7SourceBlock75KeysPart1Item1 (case7BoolAndTrue case7SourceBlock75KeysPart1Item2 (case7BoolAndTrue case7SourceBlock75KeysPart1Item3 rfl))))

private theorem case7SourceBlock75RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry231.2)))) = true := by decide +kernel

theorem case7SourceBlock75RowsPart2Item0 : case7RowOk ((75,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock75KeysPart2Item0 : decide (((75,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock75RowsPart2Item1 : case7RowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock75KeysPart2Item1 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock75RowsPart2Item2 : case7RowOk ((75,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock75KeysPart2Item2 : decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock75RowsPart2Item3 : case7RowOk ((75,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock75KeysPart2Item3 : decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock75RowsPart2 : case7RowsForBlock75Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part2, List.all_cons, List.all_nil, case7SourceBlock75RowsPart2Item0, case7SourceBlock75RowsPart2Item1, case7SourceBlock75RowsPart2Item2, case7SourceBlock75RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart2 :
    case7RowsForBlock75Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart2Item0 (case7BoolAndTrue case7SourceBlock75KeysPart2Item1 (case7BoolAndTrue case7SourceBlock75KeysPart2Item2 (case7BoolAndTrue case7SourceBlock75KeysPart2Item3 rfl))))

theorem case7SourceBlock75RowsPart3Item0 : case7RowOk ((75,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock75KeysPart3Item0 : decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock75RowsPart3Item1 : case7RowOk ((75,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock75KeysPart3Item1 : decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock75RowsPart3Item2 : case7RowOk ((75,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock75KeysPart3Item2 : decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock75RowsPart3Item3 : case7RowOk ((75,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock75KeysPart3Item3 : decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock75RowsPart3 : case7RowsForBlock75Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part3, List.all_cons, List.all_nil, case7SourceBlock75RowsPart3Item0, case7SourceBlock75RowsPart3Item1, case7SourceBlock75RowsPart3Item2, case7SourceBlock75RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart3 :
    case7RowsForBlock75Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart3Item0 (case7BoolAndTrue case7SourceBlock75KeysPart3Item1 (case7BoolAndTrue case7SourceBlock75KeysPart3Item2 (case7BoolAndTrue case7SourceBlock75KeysPart3Item3 rfl))))

private theorem case7SourceBlock75RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry242.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry248.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry258.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry232.2))) && (((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry234.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry235.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry236.2)))) = true := by decide +kernel

theorem case7SourceBlock75RowsPart4Item0 : case7RowOk ((75,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock75KeysPart4Item0 : decide (((75,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry242 case7BEntryMem242 (by decide))

theorem case7SourceBlock75RowsPart4Item1 : case7RowOk ((75,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock75KeysPart4Item1 : decide (((75,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry248 case7BEntryMem248 (by decide))

theorem case7SourceBlock75RowsPart4Item2 : case7RowOk ((75,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry258 case7BEntryMem258
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock75KeysPart4Item2 : decide (((75,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry258 case7BEntryMem258 (by decide))

theorem case7SourceBlock75RowsPart4Item3 : case7RowOk ((75,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock75KeysPart4Item3 : decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock75RowsPart4 : case7RowsForBlock75Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part4, List.all_cons, List.all_nil, case7SourceBlock75RowsPart4Item0, case7SourceBlock75RowsPart4Item1, case7SourceBlock75RowsPart4Item2, case7SourceBlock75RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart4 :
    case7RowsForBlock75Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart4Item0 (case7BoolAndTrue case7SourceBlock75KeysPart4Item1 (case7BoolAndTrue case7SourceBlock75KeysPart4Item2 (case7BoolAndTrue case7SourceBlock75KeysPart4Item3 rfl))))

theorem case7SourceBlock75RowsPart5Item0 : case7RowOk ((75,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock75KeysPart5Item0 : decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock75RowsPart5Item1 : case7RowOk ((75,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock75KeysPart5Item1 : decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock75RowsPart5Item2 : case7RowOk ((75,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock75KeysPart5Item2 : decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock75RowsPart5Item3 : case7RowOk ((75,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock75KeysPart5Item3 : decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock75RowsPart5 : case7RowsForBlock75Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part5, List.all_cons, List.all_nil, case7SourceBlock75RowsPart5Item0, case7SourceBlock75RowsPart5Item1, case7SourceBlock75RowsPart5Item2, case7SourceBlock75RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart5 :
    case7RowsForBlock75Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart5Item0 (case7BoolAndTrue case7SourceBlock75KeysPart5Item1 (case7BoolAndTrue case7SourceBlock75KeysPart5Item2 (case7BoolAndTrue case7SourceBlock75KeysPart5Item3 rfl))))

private theorem case7SourceBlock75RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry243.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry249.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry259.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry237.2))) && (((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry238.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry239.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry244.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry250.2)))) = true := by decide +kernel

theorem case7SourceBlock75RowsPart6Item0 : case7RowOk ((75,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock75KeysPart6Item0 : decide (((75,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry243 case7BEntryMem243 (by decide))

theorem case7SourceBlock75RowsPart6Item1 : case7RowOk ((75,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock75KeysPart6Item1 : decide (((75,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry249 case7BEntryMem249 (by decide))

theorem case7SourceBlock75RowsPart6Item2 : case7RowOk ((75,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry259 case7BEntryMem259
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock75KeysPart6Item2 : decide (((75,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry259 case7BEntryMem259 (by decide))

theorem case7SourceBlock75RowsPart6Item3 : case7RowOk ((75,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock75KeysPart6Item3 : decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock75RowsPart6 : case7RowsForBlock75Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part6, List.all_cons, List.all_nil, case7SourceBlock75RowsPart6Item0, case7SourceBlock75RowsPart6Item1, case7SourceBlock75RowsPart6Item2, case7SourceBlock75RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart6 :
    case7RowsForBlock75Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart6Item0 (case7BoolAndTrue case7SourceBlock75KeysPart6Item1 (case7BoolAndTrue case7SourceBlock75KeysPart6Item2 (case7BoolAndTrue case7SourceBlock75KeysPart6Item3 rfl))))

theorem case7SourceBlock75RowsPart7Item0 : case7RowOk ((75,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock75KeysPart7Item0 : decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock75RowsPart7Item1 : case7RowOk ((75,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock75KeysPart7Item1 : decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock75RowsPart7Item2 : case7RowOk ((75,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock75KeysPart7Item2 : decide (((75,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry244 case7BEntryMem244 (by decide))

theorem case7SourceBlock75RowsPart7Item3 : case7RowOk ((75,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock75KeysPart7Item3 : decide (((75,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry250 case7BEntryMem250 (by decide))

theorem case7SourceBlock75RowsPart7 : case7RowsForBlock75Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part7, List.all_cons, List.all_nil, case7SourceBlock75RowsPart7Item0, case7SourceBlock75RowsPart7Item1, case7SourceBlock75RowsPart7Item2, case7SourceBlock75RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart7 :
    case7RowsForBlock75Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart7Item0 (case7BoolAndTrue case7SourceBlock75KeysPart7Item1 (case7BoolAndTrue case7SourceBlock75KeysPart7Item2 (case7BoolAndTrue case7SourceBlock75KeysPart7Item3 rfl))))

private theorem case7SourceBlock75RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry260.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry240.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry245.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry251.2))) && (((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry261.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry252.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry262.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry246.2)))) = true := by decide +kernel

theorem case7SourceBlock75RowsPart8Item0 : case7RowOk ((75,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry260 case7BEntryMem260
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock75KeysPart8Item0 : decide (((75,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry260 case7BEntryMem260 (by decide))

theorem case7SourceBlock75RowsPart8Item1 : case7RowOk ((75,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock75KeysPart8Item1 : decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock75RowsPart8Item2 : case7RowOk ((75,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock75KeysPart8Item2 : decide (((75,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry245 case7BEntryMem245 (by decide))

theorem case7SourceBlock75RowsPart8Item3 : case7RowOk ((75,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock75KeysPart8Item3 : decide (((75,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry251 case7BEntryMem251 (by decide))

theorem case7SourceBlock75RowsPart8 : case7RowsForBlock75Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part8, List.all_cons, List.all_nil, case7SourceBlock75RowsPart8Item0, case7SourceBlock75RowsPart8Item1, case7SourceBlock75RowsPart8Item2, case7SourceBlock75RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart8 :
    case7RowsForBlock75Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart8Item0 (case7BoolAndTrue case7SourceBlock75KeysPart8Item1 (case7BoolAndTrue case7SourceBlock75KeysPart8Item2 (case7BoolAndTrue case7SourceBlock75KeysPart8Item3 rfl))))

theorem case7SourceBlock75RowsPart9Item0 : case7RowOk ((75,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry261 case7BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock75KeysPart9Item0 : decide (((75,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry261 case7BEntryMem261 (by decide))

theorem case7SourceBlock75RowsPart9Item1 : case7RowOk ((75,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock75KeysPart9Item1 : decide (((75,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry252 case7BEntryMem252 (by decide))

theorem case7SourceBlock75RowsPart9Item2 : case7RowOk ((75,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry262 case7BEntryMem262
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock75KeysPart9Item2 : decide (((75,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry262 case7BEntryMem262 (by decide))

theorem case7SourceBlock75RowsPart9Item3 : case7RowOk ((75,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock75KeysPart9Item3 : decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock75RowsPart9 : case7RowsForBlock75Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part9, List.all_cons, List.all_nil, case7SourceBlock75RowsPart9Item0, case7SourceBlock75RowsPart9Item1, case7SourceBlock75RowsPart9Item2, case7SourceBlock75RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart9 :
    case7RowsForBlock75Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart9Item0 (case7BoolAndTrue case7SourceBlock75KeysPart9Item1 (case7BoolAndTrue case7SourceBlock75KeysPart9Item2 (case7BoolAndTrue case7SourceBlock75KeysPart9Item3 rfl))))

private theorem case7SourceBlock75RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry253.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry254.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry263.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry264.2))) && (((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry255.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry265.2)) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry266.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry267.2)))) = true := by decide +kernel

theorem case7SourceBlock75RowsPart10Item0 : case7RowOk ((75,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock75KeysPart10Item0 : decide (((75,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry253 case7BEntryMem253 (by decide))

theorem case7SourceBlock75RowsPart10Item1 : case7RowOk ((75,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock75KeysPart10Item1 : decide (((75,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry254 case7BEntryMem254 (by decide))

theorem case7SourceBlock75RowsPart10Item2 : case7RowOk ((75,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock75KeysPart10Item2 : decide (((75,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry263 case7BEntryMem263 (by decide))

theorem case7SourceBlock75RowsPart10Item3 : case7RowOk ((75,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock75KeysPart10Item3 : decide (((75,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry264 case7BEntryMem264 (by decide))

theorem case7SourceBlock75RowsPart10 : case7RowsForBlock75Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part10, List.all_cons, List.all_nil, case7SourceBlock75RowsPart10Item0, case7SourceBlock75RowsPart10Item1, case7SourceBlock75RowsPart10Item2, case7SourceBlock75RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart10 :
    case7RowsForBlock75Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart10Item0 (case7BoolAndTrue case7SourceBlock75KeysPart10Item1 (case7BoolAndTrue case7SourceBlock75KeysPart10Item2 (case7BoolAndTrue case7SourceBlock75KeysPart10Item3 rfl))))

theorem case7SourceBlock75RowsPart11Item0 : case7RowOk ((75,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock75KeysPart11Item0 : decide (((75,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry255 case7BEntryMem255 (by decide))

theorem case7SourceBlock75RowsPart11Item1 : case7RowOk ((75,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock75KeysPart11Item1 : decide (((75,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry265 case7BEntryMem265 (by decide))

theorem case7SourceBlock75RowsPart11Item2 : case7RowOk ((75,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock75KeysPart11Item2 : decide (((75,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry266 case7BEntryMem266 (by decide))

theorem case7SourceBlock75RowsPart11Item3 : case7RowOk ((75,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock75KeysPart11Item3 : decide (((75,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry267 case7BEntryMem267 (by decide))

theorem case7SourceBlock75RowsPart11 : case7RowsForBlock75Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part11, List.all_cons, List.all_nil, case7SourceBlock75RowsPart11Item0, case7SourceBlock75RowsPart11Item1, case7SourceBlock75RowsPart11Item2, case7SourceBlock75RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart11 :
    case7RowsForBlock75Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart11Item0 (case7BoolAndTrue case7SourceBlock75KeysPart11Item1 (case7BoolAndTrue case7SourceBlock75KeysPart11Item2 (case7BoolAndTrue case7SourceBlock75KeysPart11Item3 rfl))))

private theorem case7SourceBlock75RowsPart12Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry241.2) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry247.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry256.2))) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry268.2) && ((sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry257.2) && (sparseRow (case7LookupBlock case7BlockCache 75) case7BEntry269.2)))) = true := by decide +kernel

theorem case7SourceBlock75RowsPart12Item0 : case7RowOk ((75,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart12Item0_batch).1).1)
theorem case7SourceBlock75KeysPart12Item0 : decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock75RowsPart12Item1 : case7RowOk ((75,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock75KeysPart12Item1 : decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry247 case7BEntryMem247 (by decide))

theorem case7SourceBlock75RowsPart12Item2 : case7RowOk ((75,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry256 case7BEntryMem256
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock75KeysPart12Item2 : decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry256 case7BEntryMem256 (by decide))

theorem case7SourceBlock75RowsPart12Item3 : case7RowOk ((75,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry268 case7BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart12Item0_batch).2).1)
theorem case7SourceBlock75KeysPart12Item3 : decide (((75,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry268 case7BEntryMem268 (by decide))

theorem case7SourceBlock75RowsPart12 : case7RowsForBlock75Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part12, List.all_cons, List.all_nil, case7SourceBlock75RowsPart12Item0, case7SourceBlock75RowsPart12Item1, case7SourceBlock75RowsPart12Item2, case7SourceBlock75RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock75KeysPart12 :
    case7RowsForBlock75Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart12Item0 (case7BoolAndTrue case7SourceBlock75KeysPart12Item1 (case7BoolAndTrue case7SourceBlock75KeysPart12Item2 (case7BoolAndTrue case7SourceBlock75KeysPart12Item3 rfl))))

theorem case7SourceBlock75RowsPart13Item0 : case7RowOk ((75,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry257 case7BEntryMem257
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock75KeysPart13Item0 : decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry257 case7BEntryMem257 (by decide))

theorem case7SourceBlock75RowsPart13Item1 : case7RowOk ((75,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((75,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry269 case7BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock75RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock75KeysPart13Item1 : decide (((75,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((75,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry269 case7BEntryMem269 (by decide))

theorem case7SourceBlock75RowsPart13 : case7RowsForBlock75Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock75Part13, List.all_cons, List.all_nil, case7SourceBlock75RowsPart13Item0, case7SourceBlock75RowsPart13Item1, Bool.true_and]

theorem case7SourceBlock75KeysPart13 :
    case7RowsForBlock75Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((75,⟨3,1,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock75KeysPart13Item0 (case7BoolAndTrue case7SourceBlock75KeysPart13Item1 rfl))

theorem case7SourceBlock75Rows :
    case7RangeCheck case7ActualBlockRowsOK 75 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock75.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock75 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock75RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock75RowsPart0 p hp

theorem case7SourceBlock75Keys :
    case7RangeCheck case7ActualBlockKeysOK 75 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock75.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock75 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock75KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock75KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
