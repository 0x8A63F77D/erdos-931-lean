module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue65_0_0 : case2RowOk ((65,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case2RowKey) = case2BEntry102.1 from rfl, case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue65_0_0

theorem case2PortKey65_0_0 : decide (((65,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey65_0_0

theorem case2PortValue65_0_1 : case2RowOk ((65,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case2RowKey) = case2BEntry103.1 from rfl, case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue65_0_1

theorem case2PortKey65_0_1 : decide (((65,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey65_0_1

theorem case2PortValue65_0_2 : case2RowOk ((65,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case2RowKey) = case2BEntry104.1 from rfl, case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue65_0_2

theorem case2PortKey65_0_2 : decide (((65,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey65_0_2

theorem case2PortValue65_0_3 : case2RowOk ((65,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case2RowKey) = case2BEntry105.1 from rfl, case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue65_0_3

theorem case2PortKey65_0_3 : decide (((65,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey65_0_3

theorem case2PortValue65_0_4 : case2RowOk ((65,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case2RowKey) = case2BEntry106.1 from rfl, case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue65_0_4

theorem case2PortKey65_0_4 : decide (((65,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey65_0_4

theorem case2PortValue65_0_5 : case2RowOk ((65,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case2RowKey) = case2BEntry111.1 from rfl, case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue65_0_5

theorem case2PortKey65_0_5 : decide (((65,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey65_0_5

theorem case2PortValue65_0_6 : case2RowOk ((65,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case2RowKey) = case2BEntry112.1 from rfl, case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue65_0_6

theorem case2PortKey65_0_6 : decide (((65,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey65_0_6

theorem case2PortValue65_0_7 : case2RowOk ((65,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case2RowKey) = case2BEntry113.1 from rfl, case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue65_0_7

theorem case2PortKey65_0_7 : decide (((65,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey65_0_7

theorem case2PortValues65Part0 : case2R65Part0.all case2RowOk = true := by
  simp only [case2R65Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue65_0_0, case2PortValue65_0_1, case2PortValue65_0_2, case2PortValue65_0_3, case2PortValue65_0_4, case2PortValue65_0_5, case2PortValue65_0_6, case2PortValue65_0_7]
#print axioms case2PortValues65Part0

theorem case2PortKeys65Part0 : case2R65Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey65_0_0, case2PortKey65_0_1, case2PortKey65_0_2, case2PortKey65_0_3, case2PortKey65_0_4, case2PortKey65_0_5, case2PortKey65_0_6, case2PortKey65_0_7, True.intro⟩
#print axioms case2PortKeys65Part0

theorem case2PortValue65_1_0 : case2RowOk ((65,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case2RowKey) = case2BEntry118.1 from rfl, case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue65_1_0

theorem case2PortKey65_1_0 : decide (((65,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey65_1_0

theorem case2PortValue65_1_1 : case2RowOk ((65,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : Case2RowKey) = case2BEntry137.1 from rfl, case2PortBLookup137]
  decide +kernel
#print axioms case2PortValue65_1_1

theorem case2PortKey65_1_1 : decide (((65,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey65_1_1

theorem case2PortValue65_1_2 : case2RowOk ((65,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,0⟩ : Case2RowKey) = case2BEntry138.1 from rfl, case2PortBLookup138]
  decide +kernel
#print axioms case2PortValue65_1_2

theorem case2PortKey65_1_2 : decide (((65,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey65_1_2

theorem case2PortValue65_1_3 : case2RowOk ((65,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue65_1_3

theorem case2PortKey65_1_3 : decide (((65,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey65_1_3

theorem case2PortValue65_1_4 : case2RowOk ((65,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue65_1_4

theorem case2PortKey65_1_4 : decide (((65,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey65_1_4

theorem case2PortValue65_1_5 : case2RowOk ((65,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue65_1_5

theorem case2PortKey65_1_5 : decide (((65,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey65_1_5

theorem case2PortValue65_1_6 : case2RowOk ((65,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue65_1_6

theorem case2PortKey65_1_6 : decide (((65,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey65_1_6

theorem case2PortValue65_1_7 : case2RowOk ((65,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue65_1_7

theorem case2PortKey65_1_7 : decide (((65,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey65_1_7

theorem case2PortValues65Part1 : case2R65Part1.all case2RowOk = true := by
  simp only [case2R65Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue65_1_0, case2PortValue65_1_1, case2PortValue65_1_2, case2PortValue65_1_3, case2PortValue65_1_4, case2PortValue65_1_5, case2PortValue65_1_6, case2PortValue65_1_7]
#print axioms case2PortValues65Part1

theorem case2PortKeys65Part1 : case2R65Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey65_1_0, case2PortKey65_1_1, case2PortKey65_1_2, case2PortKey65_1_3, case2PortKey65_1_4, case2PortKey65_1_5, case2PortKey65_1_6, case2PortKey65_1_7, True.intro⟩
#print axioms case2PortKeys65Part1

theorem case2PortValue65_2_0 : case2RowOk ((65,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue65_2_0

theorem case2PortKey65_2_0 : decide (((65,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey65_2_0

theorem case2PortValue65_2_1 : case2RowOk ((65,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue65_2_1

theorem case2PortKey65_2_1 : decide (((65,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey65_2_1

theorem case2PortValue65_2_2 : case2RowOk ((65,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue65_2_2

theorem case2PortKey65_2_2 : decide (((65,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey65_2_2

theorem case2PortValue65_2_3 : case2RowOk ((65,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue65_2_3

theorem case2PortKey65_2_3 : decide (((65,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey65_2_3

theorem case2PortValue65_2_4 : case2RowOk ((65,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case2RowKey) = case2BEntry159.1 from rfl, case2PortBLookup159]
  decide +kernel
#print axioms case2PortValue65_2_4

theorem case2PortKey65_2_4 : decide (((65,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey65_2_4

theorem case2PortValue65_2_5 : case2RowOk ((65,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case2RowKey) = case2BEntry163.1 from rfl, case2PortBLookup163]
  decide +kernel
#print axioms case2PortValue65_2_5

theorem case2PortKey65_2_5 : decide (((65,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey65_2_5

theorem case2PortValues65Part2 : case2R65Part2.all case2RowOk = true := by
  simp only [case2R65Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue65_2_0, case2PortValue65_2_1, case2PortValue65_2_2, case2PortValue65_2_3, case2PortValue65_2_4, case2PortValue65_2_5]
#print axioms case2PortValues65Part2

theorem case2PortKeys65Part2 : case2R65Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey65_2_0, case2PortKey65_2_1, case2PortKey65_2_2, case2PortKey65_2_3, case2PortKey65_2_4, case2PortKey65_2_5, True.intro⟩
#print axioms case2PortKeys65Part2

theorem case2PortValues65 : case2R65.all case2RowOk = true := by
  simp only [case2R65, List.all_append, Bool.true_and, case2PortValues65Part0, case2PortValues65Part1, case2PortValues65Part2]
#print axioms case2PortValues65

theorem case2PortKeys65 : case2R65.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65, List.all_append, Bool.true_and, case2PortKeys65Part0, case2PortKeys65Part1, case2PortKeys65Part2]
#print axioms case2PortKeys65

end Conjectures.Erdos.P931.FourThree
