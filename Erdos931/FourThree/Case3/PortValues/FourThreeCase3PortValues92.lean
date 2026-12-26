module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue92_0_0 : case3RowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue92_0_0

theorem case3PortKey92_0_0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey92_0_0

theorem case3PortValue92_0_1 : case3RowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue92_0_1

theorem case3PortKey92_0_1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey92_0_1

theorem case3PortValue92_0_2 : case3RowOk ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue92_0_2

theorem case3PortKey92_0_2 : decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey92_0_2

theorem case3PortValue92_0_3 : case3RowOk ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue92_0_3

theorem case3PortKey92_0_3 : decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey92_0_3

theorem case3PortValue92_0_4 : case3RowOk ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue92_0_4

theorem case3PortKey92_0_4 : decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey92_0_4

theorem case3PortValue92_0_5 : case3RowOk ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue92_0_5

theorem case3PortKey92_0_5 : decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey92_0_5

theorem case3PortValue92_0_6 : case3RowOk ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue92_0_6

theorem case3PortKey92_0_6 : decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey92_0_6

theorem case3PortValue92_0_7 : case3RowOk ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue92_0_7

theorem case3PortKey92_0_7 : decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey92_0_7

theorem case3PortValues92Part0 : case3R92Part0.all case3RowOk = true := by
  simp only [case3R92Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue92_0_0, case3PortValue92_0_1, case3PortValue92_0_2, case3PortValue92_0_3, case3PortValue92_0_4, case3PortValue92_0_5, case3PortValue92_0_6, case3PortValue92_0_7]
#print axioms case3PortValues92Part0

theorem case3PortKeys92Part0 : case3R92Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R92Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey92_0_0, case3PortKey92_0_1, case3PortKey92_0_2, case3PortKey92_0_3, case3PortKey92_0_4, case3PortKey92_0_5, case3PortKey92_0_6, case3PortKey92_0_7, True.intro⟩
#print axioms case3PortKeys92Part0

theorem case3PortValue92_1_0 : case3RowOk ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue92_1_0

theorem case3PortKey92_1_0 : decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey92_1_0

theorem case3PortValue92_1_1 : case3RowOk ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue92_1_1

theorem case3PortKey92_1_1 : decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey92_1_1

theorem case3PortValues92Part1 : case3R92Part1.all case3RowOk = true := by
  simp only [case3R92Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue92_1_0, case3PortValue92_1_1]
#print axioms case3PortValues92Part1

theorem case3PortKeys92Part1 : case3R92Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R92Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey92_1_0, case3PortKey92_1_1, True.intro⟩
#print axioms case3PortKeys92Part1

theorem case3PortValues92 : case3R92.all case3RowOk = true := by
  simp only [case3R92, List.all_append, Bool.true_and, case3PortValues92Part0, case3PortValues92Part1]
#print axioms case3PortValues92

theorem case3PortKeys92 : case3R92.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R92, List.all_append, Bool.true_and, case3PortKeys92Part0, case3PortKeys92Part1]
#print axioms case3PortKeys92

end Conjectures.Erdos.P931.FourThree
