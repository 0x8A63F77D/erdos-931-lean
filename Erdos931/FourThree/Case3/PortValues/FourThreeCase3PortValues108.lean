module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue108_0_0 : case3RowOk ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue108_0_0

theorem case3PortKey108_0_0 : decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey108_0_0

theorem case3PortValue108_0_1 : case3RowOk ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue108_0_1

theorem case3PortKey108_0_1 : decide (((108,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey108_0_1

theorem case3PortValue108_0_2 : case3RowOk ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue108_0_2

theorem case3PortKey108_0_2 : decide (((108,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey108_0_2

theorem case3PortValue108_0_3 : case3RowOk ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue108_0_3

theorem case3PortKey108_0_3 : decide (((108,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey108_0_3

theorem case3PortValue108_0_4 : case3RowOk ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue108_0_4

theorem case3PortKey108_0_4 : decide (((108,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey108_0_4

theorem case3PortValue108_0_5 : case3RowOk ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue108_0_5

theorem case3PortKey108_0_5 : decide (((108,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey108_0_5

theorem case3PortValues108Part0 : case3R108Part0.all case3RowOk = true := by
  simp only [case3R108Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue108_0_0, case3PortValue108_0_1, case3PortValue108_0_2, case3PortValue108_0_3, case3PortValue108_0_4, case3PortValue108_0_5]
#print axioms case3PortValues108Part0

theorem case3PortKeys108Part0 : case3R108Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R108Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey108_0_0, case3PortKey108_0_1, case3PortKey108_0_2, case3PortKey108_0_3, case3PortKey108_0_4, case3PortKey108_0_5, True.intro⟩
#print axioms case3PortKeys108Part0

theorem case3PortValues108 : case3R108.all case3RowOk = true := case3PortValues108Part0
#print axioms case3PortValues108

theorem case3PortKeys108 : case3R108.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys108Part0
#print axioms case3PortKeys108

end Conjectures.Erdos.P931.FourThree
