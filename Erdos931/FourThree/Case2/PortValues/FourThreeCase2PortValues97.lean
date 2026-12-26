module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue97_0_0 : case2RowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue97_0_0

theorem case2PortKey97_0_0 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey97_0_0

theorem case2PortValue97_0_1 : case2RowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue97_0_1

theorem case2PortKey97_0_1 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey97_0_1

theorem case2PortValue97_0_2 : case2RowOk ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue97_0_2

theorem case2PortKey97_0_2 : decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey97_0_2

theorem case2PortValue97_0_3 : case2RowOk ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue97_0_3

theorem case2PortKey97_0_3 : decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey97_0_3

theorem case2PortValue97_0_4 : case2RowOk ((97,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue97_0_4

theorem case2PortKey97_0_4 : decide (((97,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey97_0_4

theorem case2PortValue97_0_5 : case2RowOk ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue97_0_5

theorem case2PortKey97_0_5 : decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey97_0_5

theorem case2PortValue97_0_6 : case2RowOk ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue97_0_6

theorem case2PortKey97_0_6 : decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey97_0_6

theorem case2PortValue97_0_7 : case2RowOk ((97,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue97_0_7

theorem case2PortKey97_0_7 : decide (((97,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey97_0_7

theorem case2PortValues97Part0 : case2R97Part0.all case2RowOk = true := by
  simp only [case2R97Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue97_0_0, case2PortValue97_0_1, case2PortValue97_0_2, case2PortValue97_0_3, case2PortValue97_0_4, case2PortValue97_0_5, case2PortValue97_0_6, case2PortValue97_0_7]
#print axioms case2PortValues97Part0

theorem case2PortKeys97Part0 : case2R97Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R97Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey97_0_0, case2PortKey97_0_1, case2PortKey97_0_2, case2PortKey97_0_3, case2PortKey97_0_4, case2PortKey97_0_5, case2PortKey97_0_6, case2PortKey97_0_7, True.intro⟩
#print axioms case2PortKeys97Part0

theorem case2PortValue97_1_0 : case2RowOk ((97,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue97_1_0

theorem case2PortKey97_1_0 : decide (((97,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey97_1_0

theorem case2PortValue97_1_1 : case2RowOk ((97,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case2RowKey) = case2BEntry173.1 from rfl, case2PortBLookup173]
  decide +kernel
#print axioms case2PortValue97_1_1

theorem case2PortKey97_1_1 : decide (((97,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey97_1_1

theorem case2PortValues97Part1 : case2R97Part1.all case2RowOk = true := by
  simp only [case2R97Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue97_1_0, case2PortValue97_1_1]
#print axioms case2PortValues97Part1

theorem case2PortKeys97Part1 : case2R97Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R97Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey97_1_0, case2PortKey97_1_1, True.intro⟩
#print axioms case2PortKeys97Part1

theorem case2PortValues97 : case2R97.all case2RowOk = true := by
  simp only [case2R97, List.all_append, Bool.true_and, case2PortValues97Part0, case2PortValues97Part1]
#print axioms case2PortValues97

theorem case2PortKeys97 : case2R97.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R97, List.all_append, Bool.true_and, case2PortKeys97Part0, case2PortKeys97Part1]
#print axioms case2PortKeys97

end Conjectures.Erdos.P931.FourThree
