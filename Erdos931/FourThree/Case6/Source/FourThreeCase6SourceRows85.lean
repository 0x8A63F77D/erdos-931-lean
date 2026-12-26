module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock85Enum :
    case6RangeCheck case6RowBlockCheck 85 1 = true := by decide +kernel

theorem case6SourceBlock85RowsPart0Item0 : case6RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock85KeysPart0Item0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock85RowsPart0Item1 : case6RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock85KeysPart0Item1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock85RowsPart0Item2 : case6RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120
    (by decide) (by decide +kernel)
theorem case6SourceBlock85KeysPart0Item2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry120 case6BEntryMem120 (by decide))

theorem case6SourceBlock85RowsPart0Item3 : case6RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128
    (by decide) (by decide +kernel)
theorem case6SourceBlock85KeysPart0Item3 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry128 case6BEntryMem128 (by decide))

theorem case6SourceBlock85RowsPart0 : case6RowsForBlock85Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock85Part0, List.all_cons, List.all_nil, case6SourceBlock85RowsPart0Item0, case6SourceBlock85RowsPart0Item1, case6SourceBlock85RowsPart0Item2, case6SourceBlock85RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock85KeysPart0 :
    case6RowsForBlock85Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock85KeysPart0Item0 (case6BoolAndTrue case6SourceBlock85KeysPart0Item1 (case6BoolAndTrue case6SourceBlock85KeysPart0Item2 (case6BoolAndTrue case6SourceBlock85KeysPart0Item3 rfl))))

theorem case6SourceBlock85Rows :
    case6RangeCheck case6ActualBlockRowsOK 85 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock85.all case6RowOk) = true
  exact case6SourceBlock85RowsPart0

theorem case6SourceBlock85Keys :
    case6RangeCheck case6ActualBlockKeysOK 85 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock85.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock85KeysPart0

end Conjectures.Erdos.P931.FourThree
