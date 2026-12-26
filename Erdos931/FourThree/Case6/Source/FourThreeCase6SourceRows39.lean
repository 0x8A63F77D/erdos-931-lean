module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock39Enum :
    case6RangeCheck case6RowBlockCheck 39 1 = true := by decide +kernel

theorem case6SourceBlock39RowsPart0Item0 : case6RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock39KeysPart0Item0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock39RowsPart0Item1 : case6RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (by decide +kernel)
theorem case6SourceBlock39KeysPart0Item1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock39RowsPart0Item2 : case6RowOk ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (by decide +kernel)
theorem case6SourceBlock39KeysPart0Item2 : decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock39RowsPart0Item3 : case6RowOk ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (by decide +kernel)
theorem case6SourceBlock39KeysPart0Item3 : decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock39RowsPart0 : case6RowsForBlock39Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock39Part0, List.all_cons, List.all_nil, case6SourceBlock39RowsPart0Item0, case6SourceBlock39RowsPart0Item1, case6SourceBlock39RowsPart0Item2, case6SourceBlock39RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock39KeysPart0 :
    case6RowsForBlock39Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock39KeysPart0Item0 (case6BoolAndTrue case6SourceBlock39KeysPart0Item1 (case6BoolAndTrue case6SourceBlock39KeysPart0Item2 (case6BoolAndTrue case6SourceBlock39KeysPart0Item3 rfl))))

theorem case6SourceBlock39Rows :
    case6RangeCheck case6ActualBlockRowsOK 39 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock39.all case6RowOk) = true
  exact case6SourceBlock39RowsPart0

theorem case6SourceBlock39Keys :
    case6RangeCheck case6ActualBlockKeysOK 39 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock39.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock39KeysPart0

end Conjectures.Erdos.P931.FourThree
