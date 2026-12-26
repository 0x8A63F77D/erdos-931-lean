module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue103_0_0 : case3RowOk ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue103_0_0

theorem case3PortKey103_0_0 : decide (((103,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey103_0_0

theorem case3PortValue103_0_1 : case3RowOk ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue103_0_1

theorem case3PortKey103_0_1 : decide (((103,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey103_0_1

theorem case3PortValue103_0_2 : case3RowOk ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue103_0_2

theorem case3PortKey103_0_2 : decide (((103,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey103_0_2

theorem case3PortValue103_0_3 : case3RowOk ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue103_0_3

theorem case3PortKey103_0_3 : decide (((103,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey103_0_3

theorem case3PortValue103_0_4 : case3RowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue103_0_4

theorem case3PortKey103_0_4 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey103_0_4

theorem case3PortValues103Part0 : case3R103Part0.all case3RowOk = true := by
  simp only [case3R103Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue103_0_0, case3PortValue103_0_1, case3PortValue103_0_2, case3PortValue103_0_3, case3PortValue103_0_4]
#print axioms case3PortValues103Part0

theorem case3PortKeys103Part0 : case3R103Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R103Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey103_0_0, case3PortKey103_0_1, case3PortKey103_0_2, case3PortKey103_0_3, case3PortKey103_0_4, True.intro⟩
#print axioms case3PortKeys103Part0

theorem case3PortValues103 : case3R103.all case3RowOk = true := case3PortValues103Part0
#print axioms case3PortValues103

theorem case3PortKeys103 : case3R103.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys103Part0
#print axioms case3PortKeys103

end Conjectures.Erdos.P931.FourThree
