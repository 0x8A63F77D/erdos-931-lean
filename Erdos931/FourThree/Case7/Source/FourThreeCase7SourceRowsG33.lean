module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock120Enum :
    case7RangeCheck case7RowBlockCheck 120 1 = true :=
  case7BoundedRows_check 120 (by decide +kernel)

private theorem case7SourceBlock120RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 120) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 120) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 120) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 120) case7BEntry171.2))) = true := by decide +kernel

theorem case7SourceBlock120RowsPart0Item0 : case7RowOk ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock120RowsPart0Item0_batch).1).1)
theorem case7SourceBlock120KeysPart0Item0 : decide (((120,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock120RowsPart0Item1 : case7RowOk ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock120RowsPart0Item0_batch).1).2)
theorem case7SourceBlock120KeysPart0Item1 : decide (((120,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock120RowsPart0Item2 : case7RowOk ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock120RowsPart0Item0_batch).2).1)
theorem case7SourceBlock120KeysPart0Item2 : decide (((120,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock120RowsPart0Item3 : case7RowOk ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock120RowsPart0Item0_batch).2).2)
theorem case7SourceBlock120KeysPart0Item3 : decide (((120,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock120RowsPart0 : case7RowsForBlock120Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock120Part0, List.all_cons, List.all_nil, case7SourceBlock120RowsPart0Item0, case7SourceBlock120RowsPart0Item1, case7SourceBlock120RowsPart0Item2, case7SourceBlock120RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock120KeysPart0 :
    case7RowsForBlock120Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((120,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock120KeysPart0Item0 (case7BoolAndTrue case7SourceBlock120KeysPart0Item1 (case7BoolAndTrue case7SourceBlock120KeysPart0Item2 (case7BoolAndTrue case7SourceBlock120KeysPart0Item3 rfl))))

theorem case7SourceBlock120Rows :
    case7RangeCheck case7ActualBlockRowsOK 120 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock120.all case7RowOk) = true
  exact case7SourceBlock120RowsPart0

theorem case7SourceBlock120Keys :
    case7RangeCheck case7ActualBlockKeysOK 120 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock120.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock120KeysPart0


theorem case7SourceBlock121Enum :
    case7RangeCheck case7RowBlockCheck 121 1 = true :=
  case7BoundedRows_check 121 (by decide +kernel)

private theorem case7SourceBlock121RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 121) case7BEntry160.2) = true := by decide +kernel

theorem case7SourceBlock121RowsPart0Item0 : case7RowOk ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero case7SourceBlock121RowsPart0Item0_batch)
theorem case7SourceBlock121KeysPart0Item0 : decide (((121,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock121RowsPart0 : case7RowsForBlock121Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock121Part0, List.all_cons, List.all_nil, case7SourceBlock121RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock121KeysPart0 :
    case7RowsForBlock121Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((121,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock121KeysPart0Item0 rfl)

theorem case7SourceBlock121Rows :
    case7RangeCheck case7ActualBlockRowsOK 121 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock121.all case7RowOk) = true
  exact case7SourceBlock121RowsPart0

theorem case7SourceBlock121Keys :
    case7RangeCheck case7ActualBlockKeysOK 121 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock121.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock121KeysPart0


theorem case7SourceBlock122Enum :
    case7RangeCheck case7RowBlockCheck 122 1 = true :=
  case7BoundedRows_check 122 (by decide +kernel)

private theorem case7SourceBlock122RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 122) case7BEntry225.2) = true := by decide +kernel

theorem case7SourceBlock122RowsPart0Item0 : case7RowOk ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero case7SourceBlock122RowsPart0Item0_batch)
theorem case7SourceBlock122KeysPart0Item0 : decide (((122,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock122RowsPart0 : case7RowsForBlock122Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock122Part0, List.all_cons, List.all_nil, case7SourceBlock122RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock122KeysPart0 :
    case7RowsForBlock122Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((122,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock122KeysPart0Item0 rfl)

theorem case7SourceBlock122Rows :
    case7RangeCheck case7ActualBlockRowsOK 122 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock122.all case7RowOk) = true
  exact case7SourceBlock122RowsPart0

theorem case7SourceBlock122Keys :
    case7RangeCheck case7ActualBlockKeysOK 122 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock122.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock122KeysPart0


theorem case7SourceBlock123Enum :
    case7RangeCheck case7RowBlockCheck 123 1 = true :=
  case7BoundedRows_check 123 (by decide +kernel)

private theorem case7SourceBlock123RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 123) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 123) case7BEntry226.2)) = true := by decide +kernel

theorem case7SourceBlock123RowsPart0Item0 : case7RowOk ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock123RowsPart0Item0_batch).1)
theorem case7SourceBlock123KeysPart0Item0 : decide (((123,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock123RowsPart0Item1 : case7RowOk ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock123RowsPart0Item0_batch).2)
theorem case7SourceBlock123KeysPart0Item1 : decide (((123,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock123RowsPart0 : case7RowsForBlock123Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock123Part0, List.all_cons, List.all_nil, case7SourceBlock123RowsPart0Item0, case7SourceBlock123RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock123KeysPart0 :
    case7RowsForBlock123Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((123,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((123,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock123KeysPart0Item0 (case7BoolAndTrue case7SourceBlock123KeysPart0Item1 rfl))

theorem case7SourceBlock123Rows :
    case7RangeCheck case7ActualBlockRowsOK 123 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock123.all case7RowOk) = true
  exact case7SourceBlock123RowsPart0

theorem case7SourceBlock123Keys :
    case7RangeCheck case7ActualBlockKeysOK 123 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock123.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock123KeysPart0


theorem case7SourceBlock124Enum :
    case7RangeCheck case7RowBlockCheck 124 1 = true :=
  case7BoundedRows_check 124 (by decide +kernel)

private theorem case7SourceBlock124RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 124) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 124) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 124) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 124) case7BEntry232.2))) = true := by decide +kernel

theorem case7SourceBlock124RowsPart0Item0 : case7RowOk ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock124RowsPart0Item0_batch).1).1)
theorem case7SourceBlock124KeysPart0Item0 : decide (((124,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock124RowsPart0Item1 : case7RowOk ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock124RowsPart0Item0_batch).1).2)
theorem case7SourceBlock124KeysPart0Item1 : decide (((124,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock124RowsPart0Item2 : case7RowOk ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock124RowsPart0Item0_batch).2).1)
theorem case7SourceBlock124KeysPart0Item2 : decide (((124,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock124RowsPart0Item3 : case7RowOk ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock124RowsPart0Item0_batch).2).2)
theorem case7SourceBlock124KeysPart0Item3 : decide (((124,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock124RowsPart0 : case7RowsForBlock124Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock124Part0, List.all_cons, List.all_nil, case7SourceBlock124RowsPart0Item0, case7SourceBlock124RowsPart0Item1, case7SourceBlock124RowsPart0Item2, case7SourceBlock124RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock124KeysPart0 :
    case7RowsForBlock124Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((124,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock124KeysPart0Item0 (case7BoolAndTrue case7SourceBlock124KeysPart0Item1 (case7BoolAndTrue case7SourceBlock124KeysPart0Item2 (case7BoolAndTrue case7SourceBlock124KeysPart0Item3 rfl))))

theorem case7SourceBlock124Rows :
    case7RangeCheck case7ActualBlockRowsOK 124 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock124.all case7RowOk) = true
  exact case7SourceBlock124RowsPart0

theorem case7SourceBlock124Keys :
    case7RangeCheck case7ActualBlockKeysOK 124 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock124.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock124KeysPart0


theorem case7SourceBlock125Enum :
    case7RangeCheck case7RowBlockCheck 125 1 = true :=
  case7BoundedRows_check 125 (by decide +kernel)

private theorem case7SourceBlock125RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 125) case7BEntry225.2) && ((sparseRow (case7LookupBlock case7BlockCache 125) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 125) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 125) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 125) case7BEntry232.2)) && ((sparseRow (case7LookupBlock case7BlockCache 125) case7BEntry233.2) && (sparseRow (case7LookupBlock case7BlockCache 125) case7BEntry246.2)))) = true := by decide +kernel

theorem case7SourceBlock125RowsPart0Item0 : case7RowOk ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock125RowsPart0Item0_batch).1).1)
theorem case7SourceBlock125KeysPart0Item0 : decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock125RowsPart0Item1 : case7RowOk ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock125RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock125KeysPart0Item1 : decide (((125,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock125RowsPart0Item2 : case7RowOk ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock125RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock125KeysPart0Item2 : decide (((125,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock125RowsPart0Item3 : case7RowOk ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock125RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock125KeysPart0Item3 : decide (((125,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock125RowsPart0 : case7RowsForBlock125Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock125Part0, List.all_cons, List.all_nil, case7SourceBlock125RowsPart0Item0, case7SourceBlock125RowsPart0Item1, case7SourceBlock125RowsPart0Item2, case7SourceBlock125RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock125KeysPart0 :
    case7RowsForBlock125Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock125KeysPart0Item0 (case7BoolAndTrue case7SourceBlock125KeysPart0Item1 (case7BoolAndTrue case7SourceBlock125KeysPart0Item2 (case7BoolAndTrue case7SourceBlock125KeysPart0Item3 rfl))))

theorem case7SourceBlock125RowsPart1Item0 : case7RowOk ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock125RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock125KeysPart1Item0 : decide (((125,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock125RowsPart1Item1 : case7RowOk ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock125RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock125KeysPart1Item1 : decide (((125,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock125RowsPart1Item2 : case7RowOk ((125,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((125,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock125RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock125KeysPart1Item2 : decide (((125,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((125,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry246 case7BEntryMem246 (by decide))

theorem case7SourceBlock125RowsPart1 : case7RowsForBlock125Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock125Part1, List.all_cons, List.all_nil, case7SourceBlock125RowsPart1Item0, case7SourceBlock125RowsPart1Item1, case7SourceBlock125RowsPart1Item2, Bool.true_and]

theorem case7SourceBlock125KeysPart1 :
    case7RowsForBlock125Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((125,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((125,⟨3,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock125KeysPart1Item0 (case7BoolAndTrue case7SourceBlock125KeysPart1Item1 (case7BoolAndTrue case7SourceBlock125KeysPart1Item2 rfl)))

theorem case7SourceBlock125Rows :
    case7RangeCheck case7ActualBlockRowsOK 125 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock125.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock125 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock125RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock125RowsPart0 p hp

theorem case7SourceBlock125Keys :
    case7RangeCheck case7ActualBlockKeysOK 125 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock125.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock125 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock125KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock125KeysPart0 p hp


theorem case7SourceBlock126Enum :
    case7RangeCheck case7RowBlockCheck 126 1 = true :=
  case7BoundedRows_check 126 (by decide +kernel)

private theorem case7SourceBlock126RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 126) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 126) case7BEntry161.2)) = true := by decide +kernel

theorem case7SourceBlock126RowsPart0Item0 : case7RowOk ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock126RowsPart0Item0_batch).1)
theorem case7SourceBlock126KeysPart0Item0 : decide (((126,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock126RowsPart0Item1 : case7RowOk ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock126RowsPart0Item0_batch).2)
theorem case7SourceBlock126KeysPart0Item1 : decide (((126,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock126RowsPart0 : case7RowsForBlock126Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock126Part0, List.all_cons, List.all_nil, case7SourceBlock126RowsPart0Item0, case7SourceBlock126RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock126KeysPart0 :
    case7RowsForBlock126Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((126,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((126,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock126KeysPart0Item0 (case7BoolAndTrue case7SourceBlock126KeysPart0Item1 rfl))

theorem case7SourceBlock126Rows :
    case7RangeCheck case7ActualBlockRowsOK 126 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock126.all case7RowOk) = true
  exact case7SourceBlock126RowsPart0

theorem case7SourceBlock126Keys :
    case7RangeCheck case7ActualBlockKeysOK 126 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock126.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock126KeysPart0


theorem case7SourceBlock127Enum :
    case7RangeCheck case7RowBlockCheck 127 1 = true :=
  case7BoundedRows_check 127 (by decide +kernel)

theorem case7SourceBlock127RowsPart0 : case7RowsForBlock127Part0.all case7RowOk = true := by simp [case7RowsForBlock127Part0]
theorem case7SourceBlock127KeysPart0 :
    case7RowsForBlock127Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock127Part0]

theorem case7SourceBlock127Rows :
    case7RangeCheck case7ActualBlockRowsOK 127 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock127.all case7RowOk) = true
  exact case7SourceBlock127RowsPart0

theorem case7SourceBlock127Keys :
    case7RangeCheck case7ActualBlockKeysOK 127 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock127.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock127KeysPart0


theorem case7SourceBlock128Enum :
    case7RangeCheck case7RowBlockCheck 128 1 = true :=
  case7BoundedRows_check 128 (by decide +kernel)

theorem case7SourceBlock128RowsPart0 : case7RowsForBlock128Part0.all case7RowOk = true := by simp [case7RowsForBlock128Part0]
theorem case7SourceBlock128KeysPart0 :
    case7RowsForBlock128Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock128Part0]

theorem case7SourceBlock128Rows :
    case7RangeCheck case7ActualBlockRowsOK 128 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock128.all case7RowOk) = true
  exact case7SourceBlock128RowsPart0

theorem case7SourceBlock128Keys :
    case7RangeCheck case7ActualBlockKeysOK 128 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock128.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock128KeysPart0


theorem case7SourceBlock129Enum :
    case7RangeCheck case7RowBlockCheck 129 1 = true :=
  case7BoundedRows_check 129 (by decide +kernel)

private theorem case7SourceBlock129RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 129) case7BEntry225.2) = true := by decide +kernel

theorem case7SourceBlock129RowsPart0Item0 : case7RowOk ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero case7SourceBlock129RowsPart0Item0_batch)
theorem case7SourceBlock129KeysPart0Item0 : decide (((129,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock129RowsPart0 : case7RowsForBlock129Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock129Part0, List.all_cons, List.all_nil, case7SourceBlock129RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock129KeysPart0 :
    case7RowsForBlock129Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((129,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock129KeysPart0Item0 rfl)

theorem case7SourceBlock129Rows :
    case7RangeCheck case7ActualBlockRowsOK 129 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock129.all case7RowOk) = true
  exact case7SourceBlock129RowsPart0

theorem case7SourceBlock129Keys :
    case7RangeCheck case7ActualBlockKeysOK 129 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock129.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock129KeysPart0


theorem case7SourceBlock130Enum :
    case7RangeCheck case7RowBlockCheck 130 1 = true :=
  case7BoundedRows_check 130 (by decide +kernel)

private theorem case7SourceBlock130RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 130) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 130) case7BEntry226.2)) = true := by decide +kernel

theorem case7SourceBlock130RowsPart0Item0 : case7RowOk ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock130RowsPart0Item0_batch).1)
theorem case7SourceBlock130KeysPart0Item0 : decide (((130,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock130RowsPart0Item1 : case7RowOk ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock130RowsPart0Item0_batch).2)
theorem case7SourceBlock130KeysPart0Item1 : decide (((130,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock130RowsPart0 : case7RowsForBlock130Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock130Part0, List.all_cons, List.all_nil, case7SourceBlock130RowsPart0Item0, case7SourceBlock130RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock130KeysPart0 :
    case7RowsForBlock130Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((130,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((130,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock130KeysPart0Item0 (case7BoolAndTrue case7SourceBlock130KeysPart0Item1 rfl))

theorem case7SourceBlock130Rows :
    case7RangeCheck case7ActualBlockRowsOK 130 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock130.all case7RowOk) = true
  exact case7SourceBlock130RowsPart0

theorem case7SourceBlock130Keys :
    case7RangeCheck case7ActualBlockKeysOK 130 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock130.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock130KeysPart0


theorem case7SourceBlock131Enum :
    case7RangeCheck case7RowBlockCheck 131 1 = true :=
  case7BoundedRows_check 131 (by decide +kernel)

private theorem case7SourceBlock131RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 131) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 131) case7BEntry226.2)) && ((sparseRow (case7LookupBlock case7BlockCache 131) case7BEntry227.2) && (sparseRow (case7LookupBlock case7BlockCache 131) case7BEntry232.2))) = true := by decide +kernel

theorem case7SourceBlock131RowsPart0Item0 : case7RowOk ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock131RowsPart0Item0_batch).1).1)
theorem case7SourceBlock131KeysPart0Item0 : decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock131RowsPart0Item1 : case7RowOk ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock131RowsPart0Item0_batch).1).2)
theorem case7SourceBlock131KeysPart0Item1 : decide (((131,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock131RowsPart0Item2 : case7RowOk ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock131RowsPart0Item0_batch).2).1)
theorem case7SourceBlock131KeysPart0Item2 : decide (((131,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock131RowsPart0Item3 : case7RowOk ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock131RowsPart0Item0_batch).2).2)
theorem case7SourceBlock131KeysPart0Item3 : decide (((131,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock131RowsPart0 : case7RowsForBlock131Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock131Part0, List.all_cons, List.all_nil, case7SourceBlock131RowsPart0Item0, case7SourceBlock131RowsPart0Item1, case7SourceBlock131RowsPart0Item2, case7SourceBlock131RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock131KeysPart0 :
    case7RowsForBlock131Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock131KeysPart0Item0 (case7BoolAndTrue case7SourceBlock131KeysPart0Item1 (case7BoolAndTrue case7SourceBlock131KeysPart0Item2 (case7BoolAndTrue case7SourceBlock131KeysPart0Item3 rfl))))

theorem case7SourceBlock131Rows :
    case7RangeCheck case7ActualBlockRowsOK 131 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock131.all case7RowOk) = true
  exact case7SourceBlock131RowsPart0

theorem case7SourceBlock131Keys :
    case7RangeCheck case7ActualBlockKeysOK 131 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock131.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock131KeysPart0


theorem case7SourceBlock132Enum :
    case7RangeCheck case7RowBlockCheck 132 1 = true :=
  case7BoundedRows_check 132 (by decide +kernel)

private theorem case7SourceBlock132RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 132) case7BEntry160.2) = true := by decide +kernel

theorem case7SourceBlock132RowsPart0Item0 : case7RowOk ((132,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((132,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero case7SourceBlock132RowsPart0Item0_batch)
theorem case7SourceBlock132KeysPart0Item0 : decide (((132,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((132,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock132RowsPart0 : case7RowsForBlock132Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock132Part0, List.all_cons, List.all_nil, case7SourceBlock132RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock132KeysPart0 :
    case7RowsForBlock132Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((132,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock132KeysPart0Item0 rfl)

theorem case7SourceBlock132Rows :
    case7RangeCheck case7ActualBlockRowsOK 132 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock132.all case7RowOk) = true
  exact case7SourceBlock132RowsPart0

theorem case7SourceBlock132Keys :
    case7RangeCheck case7ActualBlockKeysOK 132 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock132.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock132KeysPart0


theorem case7SourceBlock133Enum :
    case7RangeCheck case7RowBlockCheck 133 1 = true :=
  case7BoundedRows_check 133 (by decide +kernel)

theorem case7SourceBlock133RowsPart0 : case7RowsForBlock133Part0.all case7RowOk = true := by simp [case7RowsForBlock133Part0]
theorem case7SourceBlock133KeysPart0 :
    case7RowsForBlock133Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock133Part0]

theorem case7SourceBlock133Rows :
    case7RangeCheck case7ActualBlockRowsOK 133 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock133.all case7RowOk) = true
  exact case7SourceBlock133RowsPart0

theorem case7SourceBlock133Keys :
    case7RangeCheck case7ActualBlockKeysOK 133 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock133.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock133KeysPart0


theorem case7SourceBlock134Enum :
    case7RangeCheck case7RowBlockCheck 134 1 = true :=
  case7BoundedRows_check 134 (by decide +kernel)

theorem case7SourceBlock134RowsPart0 : case7RowsForBlock134Part0.all case7RowOk = true := by simp [case7RowsForBlock134Part0]
theorem case7SourceBlock134KeysPart0 :
    case7RowsForBlock134Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock134Part0]

theorem case7SourceBlock134Rows :
    case7RangeCheck case7ActualBlockRowsOK 134 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock134.all case7RowOk) = true
  exact case7SourceBlock134RowsPart0

theorem case7SourceBlock134Keys :
    case7RangeCheck case7ActualBlockKeysOK 134 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock134.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock134KeysPart0


theorem case7SourceBlock135Enum :
    case7RangeCheck case7RowBlockCheck 135 1 = true :=
  case7BoundedRows_check 135 (by decide +kernel)

theorem case7SourceBlock135RowsPart0 : case7RowsForBlock135Part0.all case7RowOk = true := by simp [case7RowsForBlock135Part0]
theorem case7SourceBlock135KeysPart0 :
    case7RowsForBlock135Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock135Part0]

theorem case7SourceBlock135Rows :
    case7RangeCheck case7ActualBlockRowsOK 135 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock135.all case7RowOk) = true
  exact case7SourceBlock135RowsPart0

theorem case7SourceBlock135Keys :
    case7RangeCheck case7ActualBlockKeysOK 135 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock135.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock135KeysPart0

end Conjectures.Erdos.P931.FourThree
