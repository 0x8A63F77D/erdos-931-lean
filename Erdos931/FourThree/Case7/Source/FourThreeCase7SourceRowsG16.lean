module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock48Enum :
    case7RangeCheck case7RowBlockCheck 48 1 = true :=
  case7BoundedRows_check 48 (by decide +kernel)

private theorem case7SourceBlock48RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 48) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 48) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 48) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 48) case7BEntry11.2))) = true := by decide +kernel

theorem case7SourceBlock48RowsPart0Item0 : case7RowOk ((48,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((48,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock48RowsPart0Item0_batch).1).1)
theorem case7SourceBlock48KeysPart0Item0 : decide (((48,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((48,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock48RowsPart0Item1 : case7RowOk ((48,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((48,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock48RowsPart0Item0_batch).1).2)
theorem case7SourceBlock48KeysPart0Item1 : decide (((48,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((48,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock48RowsPart0Item2 : case7RowOk ((48,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((48,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock48RowsPart0Item0_batch).2).1)
theorem case7SourceBlock48KeysPart0Item2 : decide (((48,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((48,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock48RowsPart0Item3 : case7RowOk ((48,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((48,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock48RowsPart0Item0_batch).2).2)
theorem case7SourceBlock48KeysPart0Item3 : decide (((48,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((48,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock48RowsPart0 : case7RowsForBlock48Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock48Part0, List.all_cons, List.all_nil, case7SourceBlock48RowsPart0Item0, case7SourceBlock48RowsPart0Item1, case7SourceBlock48RowsPart0Item2, case7SourceBlock48RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock48KeysPart0 :
    case7RowsForBlock48Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((48,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((48,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((48,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((48,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock48KeysPart0Item0 (case7BoolAndTrue case7SourceBlock48KeysPart0Item1 (case7BoolAndTrue case7SourceBlock48KeysPart0Item2 (case7BoolAndTrue case7SourceBlock48KeysPart0Item3 rfl))))

theorem case7SourceBlock48Rows :
    case7RangeCheck case7ActualBlockRowsOK 48 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock48.all case7RowOk) = true
  exact case7SourceBlock48RowsPart0

theorem case7SourceBlock48Keys :
    case7RangeCheck case7ActualBlockKeysOK 48 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock48.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock48KeysPart0


theorem case7SourceBlock49Enum :
    case7RangeCheck case7RowBlockCheck 49 1 = true :=
  case7BoundedRows_check 49 (by decide +kernel)

private theorem case7SourceBlock49RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 49) case7BEntry0.2) = true := by decide +kernel

theorem case7SourceBlock49RowsPart0Item0 : case7RowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero case7SourceBlock49RowsPart0Item0_batch)
theorem case7SourceBlock49KeysPart0Item0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock49RowsPart0 : case7RowsForBlock49Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock49Part0, List.all_cons, List.all_nil, case7SourceBlock49RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock49KeysPart0 :
    case7RowsForBlock49Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock49KeysPart0Item0 rfl)

theorem case7SourceBlock49Rows :
    case7RangeCheck case7ActualBlockRowsOK 49 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock49.all case7RowOk) = true
  exact case7SourceBlock49RowsPart0

theorem case7SourceBlock49Keys :
    case7RangeCheck case7ActualBlockKeysOK 49 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock49.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock49KeysPart0


theorem case7SourceBlock50Enum :
    case7RangeCheck case7RowBlockCheck 50 1 = true :=
  case7BoundedRows_check 50 (by decide +kernel)

private theorem case7SourceBlock50RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 50) case7BEntry65.2) = true := by decide +kernel

theorem case7SourceBlock50RowsPart0Item0 : case7RowOk ((50,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((50,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero case7SourceBlock50RowsPart0Item0_batch)
theorem case7SourceBlock50KeysPart0Item0 : decide (((50,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((50,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock50RowsPart0 : case7RowsForBlock50Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock50Part0, List.all_cons, List.all_nil, case7SourceBlock50RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock50KeysPart0 :
    case7RowsForBlock50Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock50KeysPart0Item0 rfl)

theorem case7SourceBlock50Rows :
    case7RangeCheck case7ActualBlockRowsOK 50 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock50.all case7RowOk) = true
  exact case7SourceBlock50RowsPart0

theorem case7SourceBlock50Keys :
    case7RangeCheck case7ActualBlockKeysOK 50 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock50.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock50KeysPart0


theorem case7SourceBlock51Enum :
    case7RangeCheck case7RowBlockCheck 51 1 = true :=
  case7BoundedRows_check 51 (by decide +kernel)

private theorem case7SourceBlock51RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 51) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 51) case7BEntry66.2)) = true := by decide +kernel

theorem case7SourceBlock51RowsPart0Item0 : case7RowOk ((51,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((51,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock51RowsPart0Item0_batch).1)
theorem case7SourceBlock51KeysPart0Item0 : decide (((51,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((51,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock51RowsPart0Item1 : case7RowOk ((51,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((51,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock51RowsPart0Item0_batch).2)
theorem case7SourceBlock51KeysPart0Item1 : decide (((51,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((51,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock51RowsPart0 : case7RowsForBlock51Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock51Part0, List.all_cons, List.all_nil, case7SourceBlock51RowsPart0Item0, case7SourceBlock51RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock51KeysPart0 :
    case7RowsForBlock51Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((51,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock51KeysPart0Item0 (case7BoolAndTrue case7SourceBlock51KeysPart0Item1 rfl))

theorem case7SourceBlock51Rows :
    case7RangeCheck case7ActualBlockRowsOK 51 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock51.all case7RowOk) = true
  exact case7SourceBlock51RowsPart0

theorem case7SourceBlock51Keys :
    case7RangeCheck case7ActualBlockKeysOK 51 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock51.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock51KeysPart0


theorem case7SourceBlock52Enum :
    case7RangeCheck case7RowBlockCheck 52 1 = true :=
  case7BoundedRows_check 52 (by decide +kernel)

private theorem case7SourceBlock52RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 52) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 52) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 52) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 52) case7BEntry72.2))) = true := by decide +kernel

theorem case7SourceBlock52RowsPart0Item0 : case7RowOk ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock52RowsPart0Item0_batch).1).1)
theorem case7SourceBlock52KeysPart0Item0 : decide (((52,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock52RowsPart0Item1 : case7RowOk ((52,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((52,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock52RowsPart0Item0_batch).1).2)
theorem case7SourceBlock52KeysPart0Item1 : decide (((52,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((52,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock52RowsPart0Item2 : case7RowOk ((52,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((52,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock52RowsPart0Item0_batch).2).1)
theorem case7SourceBlock52KeysPart0Item2 : decide (((52,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((52,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock52RowsPart0Item3 : case7RowOk ((52,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((52,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock52RowsPart0Item0_batch).2).2)
theorem case7SourceBlock52KeysPart0Item3 : decide (((52,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((52,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock52RowsPart0 : case7RowsForBlock52Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock52Part0, List.all_cons, List.all_nil, case7SourceBlock52RowsPart0Item0, case7SourceBlock52RowsPart0Item1, case7SourceBlock52RowsPart0Item2, case7SourceBlock52RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock52KeysPart0 :
    case7RowsForBlock52Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((52,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((52,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((52,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock52KeysPart0Item0 (case7BoolAndTrue case7SourceBlock52KeysPart0Item1 (case7BoolAndTrue case7SourceBlock52KeysPart0Item2 (case7BoolAndTrue case7SourceBlock52KeysPart0Item3 rfl))))

theorem case7SourceBlock52Rows :
    case7RangeCheck case7ActualBlockRowsOK 52 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock52.all case7RowOk) = true
  exact case7SourceBlock52RowsPart0

theorem case7SourceBlock52Keys :
    case7RangeCheck case7ActualBlockKeysOK 52 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock52.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock52KeysPart0


theorem case7SourceBlock53Enum :
    case7RangeCheck case7RowBlockCheck 53 1 = true :=
  case7BoundedRows_check 53 (by decide +kernel)

private theorem case7SourceBlock53RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 53) case7BEntry65.2) && ((sparseRow (case7LookupBlock case7BlockCache 53) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 53) case7BEntry67.2))) && (((sparseRow (case7LookupBlock case7BlockCache 53) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 53) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 53) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 53) case7BEntry86.2)))) = true := by decide +kernel

theorem case7SourceBlock53RowsPart0Item0 : case7RowOk ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock53RowsPart0Item0_batch).1).1)
theorem case7SourceBlock53KeysPart0Item0 : decide (((53,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock53RowsPart0Item1 : case7RowOk ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock53RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock53KeysPart0Item1 : decide (((53,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock53RowsPart0Item2 : case7RowOk ((53,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((53,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock53RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock53KeysPart0Item2 : decide (((53,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((53,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock53RowsPart0Item3 : case7RowOk ((53,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((53,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock53RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock53KeysPart0Item3 : decide (((53,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((53,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock53RowsPart0 : case7RowsForBlock53Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock53Part0, List.all_cons, List.all_nil, case7SourceBlock53RowsPart0Item0, case7SourceBlock53RowsPart0Item1, case7SourceBlock53RowsPart0Item2, case7SourceBlock53RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock53KeysPart0 :
    case7RowsForBlock53Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock53KeysPart0Item0 (case7BoolAndTrue case7SourceBlock53KeysPart0Item1 (case7BoolAndTrue case7SourceBlock53KeysPart0Item2 (case7BoolAndTrue case7SourceBlock53KeysPart0Item3 rfl))))

theorem case7SourceBlock53RowsPart1Item0 : case7RowOk ((53,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((53,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock53RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock53KeysPart1Item0 : decide (((53,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((53,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock53RowsPart1Item1 : case7RowOk ((53,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((53,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock53RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock53KeysPart1Item1 : decide (((53,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((53,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock53RowsPart1Item2 : case7RowOk ((53,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((53,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock53RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock53KeysPart1Item2 : decide (((53,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((53,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock53RowsPart1 : case7RowsForBlock53Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock53Part1, List.all_cons, List.all_nil, case7SourceBlock53RowsPart1Item0, case7SourceBlock53RowsPart1Item1, case7SourceBlock53RowsPart1Item2, Bool.true_and]

theorem case7SourceBlock53KeysPart1 :
    case7RowsForBlock53Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((53,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock53KeysPart1Item0 (case7BoolAndTrue case7SourceBlock53KeysPart1Item1 (case7BoolAndTrue case7SourceBlock53KeysPart1Item2 rfl)))

theorem case7SourceBlock53Rows :
    case7RangeCheck case7ActualBlockRowsOK 53 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock53.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock53 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock53RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock53RowsPart0 p hp

theorem case7SourceBlock53Keys :
    case7RangeCheck case7ActualBlockKeysOK 53 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock53.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock53 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock53KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock53KeysPart0 p hp


theorem case7SourceBlock54Enum :
    case7RangeCheck case7RowBlockCheck 54 1 = true :=
  case7BoundedRows_check 54 (by decide +kernel)

private theorem case7SourceBlock54RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 54) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 54) case7BEntry1.2)) = true := by decide +kernel

theorem case7SourceBlock54RowsPart0Item0 : case7RowOk ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock54RowsPart0Item0_batch).1)
theorem case7SourceBlock54KeysPart0Item0 : decide (((54,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock54RowsPart0Item1 : case7RowOk ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock54RowsPart0Item0_batch).2)
theorem case7SourceBlock54KeysPart0Item1 : decide (((54,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock54RowsPart0 : case7RowsForBlock54Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock54Part0, List.all_cons, List.all_nil, case7SourceBlock54RowsPart0Item0, case7SourceBlock54RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock54KeysPart0 :
    case7RowsForBlock54Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((54,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock54KeysPart0Item0 (case7BoolAndTrue case7SourceBlock54KeysPart0Item1 rfl))

theorem case7SourceBlock54Rows :
    case7RangeCheck case7ActualBlockRowsOK 54 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock54.all case7RowOk) = true
  exact case7SourceBlock54RowsPart0

theorem case7SourceBlock54Keys :
    case7RangeCheck case7ActualBlockKeysOK 54 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock54.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock54KeysPart0


theorem case7SourceBlock55Enum :
    case7RangeCheck case7RowBlockCheck 55 1 = true :=
  case7BoundedRows_check 55 (by decide +kernel)

theorem case7SourceBlock55RowsPart0 : case7RowsForBlock55Part0.all case7RowOk = true := by simp [case7RowsForBlock55Part0]
theorem case7SourceBlock55KeysPart0 :
    case7RowsForBlock55Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock55Part0]

theorem case7SourceBlock55Rows :
    case7RangeCheck case7ActualBlockRowsOK 55 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock55.all case7RowOk) = true
  exact case7SourceBlock55RowsPart0

theorem case7SourceBlock55Keys :
    case7RangeCheck case7ActualBlockKeysOK 55 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock55.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock55KeysPart0


theorem case7SourceBlock56Enum :
    case7RangeCheck case7RowBlockCheck 56 1 = true :=
  case7BoundedRows_check 56 (by decide +kernel)

theorem case7SourceBlock56RowsPart0 : case7RowsForBlock56Part0.all case7RowOk = true := by simp [case7RowsForBlock56Part0]
theorem case7SourceBlock56KeysPart0 :
    case7RowsForBlock56Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock56Part0]

theorem case7SourceBlock56Rows :
    case7RangeCheck case7ActualBlockRowsOK 56 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock56.all case7RowOk) = true
  exact case7SourceBlock56RowsPart0

theorem case7SourceBlock56Keys :
    case7RangeCheck case7ActualBlockKeysOK 56 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock56.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock56KeysPart0


theorem case7SourceBlock57Enum :
    case7RangeCheck case7RowBlockCheck 57 1 = true :=
  case7BoundedRows_check 57 (by decide +kernel)

private theorem case7SourceBlock57RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 57) case7BEntry65.2) = true := by decide +kernel

theorem case7SourceBlock57RowsPart0Item0 : case7RowOk ((57,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((57,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero case7SourceBlock57RowsPart0Item0_batch)
theorem case7SourceBlock57KeysPart0Item0 : decide (((57,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((57,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock57RowsPart0 : case7RowsForBlock57Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock57Part0, List.all_cons, List.all_nil, case7SourceBlock57RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock57KeysPart0 :
    case7RowsForBlock57Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock57KeysPart0Item0 rfl)

theorem case7SourceBlock57Rows :
    case7RangeCheck case7ActualBlockRowsOK 57 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock57.all case7RowOk) = true
  exact case7SourceBlock57RowsPart0

theorem case7SourceBlock57Keys :
    case7RangeCheck case7ActualBlockKeysOK 57 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock57.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock57KeysPart0


theorem case7SourceBlock58Enum :
    case7RangeCheck case7RowBlockCheck 58 1 = true :=
  case7BoundedRows_check 58 (by decide +kernel)

private theorem case7SourceBlock58RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 58) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 58) case7BEntry66.2)) = true := by decide +kernel

theorem case7SourceBlock58RowsPart0Item0 : case7RowOk ((58,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((58,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock58RowsPart0Item0_batch).1)
theorem case7SourceBlock58KeysPart0Item0 : decide (((58,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((58,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock58RowsPart0Item1 : case7RowOk ((58,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((58,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock58RowsPart0Item0_batch).2)
theorem case7SourceBlock58KeysPart0Item1 : decide (((58,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((58,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock58RowsPart0 : case7RowsForBlock58Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock58Part0, List.all_cons, List.all_nil, case7SourceBlock58RowsPart0Item0, case7SourceBlock58RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock58KeysPart0 :
    case7RowsForBlock58Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((58,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock58KeysPart0Item0 (case7BoolAndTrue case7SourceBlock58KeysPart0Item1 rfl))

theorem case7SourceBlock58Rows :
    case7RangeCheck case7ActualBlockRowsOK 58 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock58.all case7RowOk) = true
  exact case7SourceBlock58RowsPart0

theorem case7SourceBlock58Keys :
    case7RangeCheck case7ActualBlockKeysOK 58 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock58.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock58KeysPart0


theorem case7SourceBlock59Enum :
    case7RangeCheck case7RowBlockCheck 59 1 = true :=
  case7BoundedRows_check 59 (by decide +kernel)

private theorem case7SourceBlock59RowsPart0Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 59) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 59) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 59) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 59) case7BEntry72.2))) = true := by decide +kernel

theorem case7SourceBlock59RowsPart0Item0 : case7RowOk ((59,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((59,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock59RowsPart0Item0_batch).1).1)
theorem case7SourceBlock59KeysPart0Item0 : decide (((59,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((59,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock59RowsPart0Item1 : case7RowOk ((59,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((59,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock59RowsPart0Item0_batch).1).2)
theorem case7SourceBlock59KeysPart0Item1 : decide (((59,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((59,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock59RowsPart0Item2 : case7RowOk ((59,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((59,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock59RowsPart0Item0_batch).2).1)
theorem case7SourceBlock59KeysPart0Item2 : decide (((59,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((59,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock59RowsPart0Item3 : case7RowOk ((59,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((59,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock59RowsPart0Item0_batch).2).2)
theorem case7SourceBlock59KeysPart0Item3 : decide (((59,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((59,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock59RowsPart0 : case7RowsForBlock59Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock59Part0, List.all_cons, List.all_nil, case7SourceBlock59RowsPart0Item0, case7SourceBlock59RowsPart0Item1, case7SourceBlock59RowsPart0Item2, case7SourceBlock59RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock59KeysPart0 :
    case7RowsForBlock59Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((59,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((59,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((59,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock59KeysPart0Item0 (case7BoolAndTrue case7SourceBlock59KeysPart0Item1 (case7BoolAndTrue case7SourceBlock59KeysPart0Item2 (case7BoolAndTrue case7SourceBlock59KeysPart0Item3 rfl))))

theorem case7SourceBlock59Rows :
    case7RangeCheck case7ActualBlockRowsOK 59 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock59.all case7RowOk) = true
  exact case7SourceBlock59RowsPart0

theorem case7SourceBlock59Keys :
    case7RangeCheck case7ActualBlockKeysOK 59 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock59.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock59KeysPart0


theorem case7SourceBlock60Enum :
    case7RangeCheck case7RowBlockCheck 60 1 = true :=
  case7BoundedRows_check 60 (by decide +kernel)

private theorem case7SourceBlock60RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 60) case7BEntry0.2) = true := by decide +kernel

theorem case7SourceBlock60RowsPart0Item0 : case7RowOk ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero case7SourceBlock60RowsPart0Item0_batch)
theorem case7SourceBlock60KeysPart0Item0 : decide (((60,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock60RowsPart0 : case7RowsForBlock60Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock60Part0, List.all_cons, List.all_nil, case7SourceBlock60RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock60KeysPart0 :
    case7RowsForBlock60Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock60KeysPart0Item0 rfl)

theorem case7SourceBlock60Rows :
    case7RangeCheck case7ActualBlockRowsOK 60 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock60.all case7RowOk) = true
  exact case7SourceBlock60RowsPart0

theorem case7SourceBlock60Keys :
    case7RangeCheck case7ActualBlockKeysOK 60 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock60.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock60KeysPart0


theorem case7SourceBlock61Enum :
    case7RangeCheck case7RowBlockCheck 61 1 = true :=
  case7BoundedRows_check 61 (by decide +kernel)

theorem case7SourceBlock61RowsPart0 : case7RowsForBlock61Part0.all case7RowOk = true := by simp [case7RowsForBlock61Part0]
theorem case7SourceBlock61KeysPart0 :
    case7RowsForBlock61Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock61Part0]

theorem case7SourceBlock61Rows :
    case7RangeCheck case7ActualBlockRowsOK 61 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock61.all case7RowOk) = true
  exact case7SourceBlock61RowsPart0

theorem case7SourceBlock61Keys :
    case7RangeCheck case7ActualBlockKeysOK 61 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock61.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock61KeysPart0


theorem case7SourceBlock62Enum :
    case7RangeCheck case7RowBlockCheck 62 1 = true :=
  case7BoundedRows_check 62 (by decide +kernel)

theorem case7SourceBlock62RowsPart0 : case7RowsForBlock62Part0.all case7RowOk = true := by simp [case7RowsForBlock62Part0]
theorem case7SourceBlock62KeysPart0 :
    case7RowsForBlock62Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock62Part0]

theorem case7SourceBlock62Rows :
    case7RangeCheck case7ActualBlockRowsOK 62 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock62.all case7RowOk) = true
  exact case7SourceBlock62RowsPart0

theorem case7SourceBlock62Keys :
    case7RangeCheck case7ActualBlockKeysOK 62 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock62.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock62KeysPart0


theorem case7SourceBlock63Enum :
    case7RangeCheck case7RowBlockCheck 63 1 = true :=
  case7BoundedRows_check 63 (by decide +kernel)

theorem case7SourceBlock63RowsPart0 : case7RowsForBlock63Part0.all case7RowOk = true := by simp [case7RowsForBlock63Part0]
theorem case7SourceBlock63KeysPart0 :
    case7RowsForBlock63Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock63Part0]

theorem case7SourceBlock63Rows :
    case7RangeCheck case7ActualBlockRowsOK 63 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock63.all case7RowOk) = true
  exact case7SourceBlock63RowsPart0

theorem case7SourceBlock63Keys :
    case7RangeCheck case7ActualBlockKeysOK 63 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock63.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock63KeysPart0

end Conjectures.Erdos.P931.FourThree
