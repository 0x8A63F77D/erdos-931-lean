module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue98_0_0 : case3RowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue98_0_0

theorem case3PortKey98_0_0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey98_0_0

theorem case3PortValue98_0_1 : case3RowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue98_0_1

theorem case3PortKey98_0_1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey98_0_1

theorem case3PortValue98_0_2 : case3RowOk ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue98_0_2

theorem case3PortKey98_0_2 : decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey98_0_2

theorem case3PortValue98_0_3 : case3RowOk ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue98_0_3

theorem case3PortKey98_0_3 : decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey98_0_3

theorem case3PortValue98_0_4 : case3RowOk ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue98_0_4

theorem case3PortKey98_0_4 : decide (((98,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey98_0_4

theorem case3PortValue98_0_5 : case3RowOk ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue98_0_5

theorem case3PortKey98_0_5 : decide (((98,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey98_0_5

theorem case3PortValues98Part0 : case3R98Part0.all case3RowOk = true := by
  simp only [case3R98Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue98_0_0, case3PortValue98_0_1, case3PortValue98_0_2, case3PortValue98_0_3, case3PortValue98_0_4, case3PortValue98_0_5]
#print axioms case3PortValues98Part0

theorem case3PortKeys98Part0 : case3R98Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R98Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey98_0_0, case3PortKey98_0_1, case3PortKey98_0_2, case3PortKey98_0_3, case3PortKey98_0_4, case3PortKey98_0_5, True.intro⟩
#print axioms case3PortKeys98Part0

theorem case3PortValues98 : case3R98.all case3RowOk = true := case3PortValues98Part0
#print axioms case3PortValues98

theorem case3PortKeys98 : case3R98.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys98Part0
#print axioms case3PortKeys98

end Conjectures.Erdos.P931.FourThree
