module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue90_0_0 : case2RowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue90_0_0

theorem case2PortKey90_0_0 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey90_0_0

theorem case2PortValue90_0_1 : case2RowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue90_0_1

theorem case2PortKey90_0_1 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey90_0_1

theorem case2PortValue90_0_2 : case2RowOk ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue90_0_2

theorem case2PortKey90_0_2 : decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey90_0_2

theorem case2PortValue90_0_3 : case2RowOk ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue90_0_3

theorem case2PortKey90_0_3 : decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey90_0_3

theorem case2PortValue90_0_4 : case2RowOk ((90,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue90_0_4

theorem case2PortKey90_0_4 : decide (((90,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey90_0_4

theorem case2PortValue90_0_5 : case2RowOk ((90,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case2RowKey) = case2BEntry164.1 from rfl, case2PortBLookup164]
  decide +kernel
#print axioms case2PortValue90_0_5

theorem case2PortKey90_0_5 : decide (((90,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey90_0_5

theorem case2PortValue90_0_6 : case2RowOk ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue90_0_6

theorem case2PortKey90_0_6 : decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey90_0_6

theorem case2PortValue90_0_7 : case2RowOk ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue90_0_7

theorem case2PortKey90_0_7 : decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey90_0_7

theorem case2PortValues90Part0 : case2R90Part0.all case2RowOk = true := by
  simp only [case2R90Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue90_0_0, case2PortValue90_0_1, case2PortValue90_0_2, case2PortValue90_0_3, case2PortValue90_0_4, case2PortValue90_0_5, case2PortValue90_0_6, case2PortValue90_0_7]
#print axioms case2PortValues90Part0

theorem case2PortKeys90Part0 : case2R90Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R90Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey90_0_0, case2PortKey90_0_1, case2PortKey90_0_2, case2PortKey90_0_3, case2PortKey90_0_4, case2PortKey90_0_5, case2PortKey90_0_6, case2PortKey90_0_7, True.intro⟩
#print axioms case2PortKeys90Part0

theorem case2PortValue90_1_0 : case2RowOk ((90,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue90_1_0

theorem case2PortKey90_1_0 : decide (((90,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey90_1_0

theorem case2PortValue90_1_1 : case2RowOk ((90,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case2RowKey) = case2BEntry165.1 from rfl, case2PortBLookup165]
  decide +kernel
#print axioms case2PortValue90_1_1

theorem case2PortKey90_1_1 : decide (((90,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey90_1_1

theorem case2PortValue90_1_2 : case2RowOk ((90,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue90_1_2

theorem case2PortKey90_1_2 : decide (((90,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey90_1_2

theorem case2PortValue90_1_3 : case2RowOk ((90,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case2RowKey) = case2BEntry166.1 from rfl, case2PortBLookup166]
  decide +kernel
#print axioms case2PortValue90_1_3

theorem case2PortKey90_1_3 : decide (((90,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey90_1_3

theorem case2PortValue90_1_4 : case2RowOk ((90,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case2RowKey) = case2BEntry173.1 from rfl, case2PortBLookup173]
  decide +kernel
#print axioms case2PortValue90_1_4

theorem case2PortKey90_1_4 : decide (((90,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey90_1_4

theorem case2PortValue90_1_5 : case2RowOk ((90,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case2RowKey) = case2BEntry181.1 from rfl, case2PortBLookup181]
  decide +kernel
#print axioms case2PortValue90_1_5

theorem case2PortKey90_1_5 : decide (((90,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey90_1_5

theorem case2PortValues90Part1 : case2R90Part1.all case2RowOk = true := by
  simp only [case2R90Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue90_1_0, case2PortValue90_1_1, case2PortValue90_1_2, case2PortValue90_1_3, case2PortValue90_1_4, case2PortValue90_1_5]
#print axioms case2PortValues90Part1

theorem case2PortKeys90Part1 : case2R90Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R90Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey90_1_0, case2PortKey90_1_1, case2PortKey90_1_2, case2PortKey90_1_3, case2PortKey90_1_4, case2PortKey90_1_5, True.intro⟩
#print axioms case2PortKeys90Part1

theorem case2PortValues90 : case2R90.all case2RowOk = true := by
  simp only [case2R90, List.all_append, Bool.true_and, case2PortValues90Part0, case2PortValues90Part1]
#print axioms case2PortValues90

theorem case2PortKeys90 : case2R90.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R90, List.all_append, Bool.true_and, case2PortKeys90Part0, case2PortKeys90Part1]
#print axioms case2PortKeys90

end Conjectures.Erdos.P931.FourThree
