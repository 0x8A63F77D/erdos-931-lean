module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue69_0_0 : case2RowOk ((69,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue69_0_0

theorem case2PortKey69_0_0 : decide (((69,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey69_0_0

theorem case2PortValue69_0_1 : case2RowOk ((69,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue69_0_1

theorem case2PortKey69_0_1 : decide (((69,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey69_0_1

theorem case2PortValue69_0_2 : case2RowOk ((69,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue69_0_2

theorem case2PortKey69_0_2 : decide (((69,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey69_0_2

theorem case2PortValue69_0_3 : case2RowOk ((69,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue69_0_3

theorem case2PortKey69_0_3 : decide (((69,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey69_0_3

theorem case2PortValue69_0_4 : case2RowOk ((69,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue69_0_4

theorem case2PortKey69_0_4 : decide (((69,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey69_0_4

theorem case2PortValue69_0_5 : case2RowOk ((69,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case2RowKey) = case2BEntry164.1 from rfl, case2PortBLookup164]
  decide +kernel
#print axioms case2PortValue69_0_5

theorem case2PortKey69_0_5 : decide (((69,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey69_0_5

theorem case2PortValue69_0_6 : case2RowOk ((69,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case2RowKey) = case2BEntry169.1 from rfl, case2PortBLookup169]
  decide +kernel
#print axioms case2PortValue69_0_6

theorem case2PortKey69_0_6 : decide (((69,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey69_0_6

theorem case2PortValue69_0_7 : case2RowOk ((69,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : Case2RowKey) = case2BEntry177.1 from rfl, case2PortBLookup177]
  decide +kernel
#print axioms case2PortValue69_0_7

theorem case2PortKey69_0_7 : decide (((69,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem177)
#print axioms case2PortKey69_0_7

theorem case2PortValues69Part0 : case2R69Part0.all case2RowOk = true := by
  simp only [case2R69Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_0_0, case2PortValue69_0_1, case2PortValue69_0_2, case2PortValue69_0_3, case2PortValue69_0_4, case2PortValue69_0_5, case2PortValue69_0_6, case2PortValue69_0_7]
#print axioms case2PortValues69Part0

theorem case2PortKeys69Part0 : case2R69Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_0_0, case2PortKey69_0_1, case2PortKey69_0_2, case2PortKey69_0_3, case2PortKey69_0_4, case2PortKey69_0_5, case2PortKey69_0_6, case2PortKey69_0_7, True.intro⟩
#print axioms case2PortKeys69Part0

theorem case2PortValue69_1_0 : case2RowOk ((69,⟨3,1,1,1,8,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,8,0⟩ : Case2RowKey) = case2BEntry188.1 from rfl, case2PortBLookup188]
  decide +kernel
#print axioms case2PortValue69_1_0

theorem case2PortKey69_1_0 : decide (((69,⟨3,1,1,1,8,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem188)
#print axioms case2PortKey69_1_0

theorem case2PortValue69_1_1 : case2RowOk ((69,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue69_1_1

theorem case2PortKey69_1_1 : decide (((69,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey69_1_1

theorem case2PortValue69_1_2 : case2RowOk ((69,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue69_1_2

theorem case2PortKey69_1_2 : decide (((69,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey69_1_2

theorem case2PortValue69_1_3 : case2RowOk ((69,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue69_1_3

theorem case2PortKey69_1_3 : decide (((69,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey69_1_3

theorem case2PortValue69_1_4 : case2RowOk ((69,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case2RowKey) = case2BEntry165.1 from rfl, case2PortBLookup165]
  decide +kernel
#print axioms case2PortValue69_1_4

theorem case2PortKey69_1_4 : decide (((69,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey69_1_4

theorem case2PortValue69_1_5 : case2RowOk ((69,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case2RowKey) = case2BEntry170.1 from rfl, case2PortBLookup170]
  decide +kernel
#print axioms case2PortValue69_1_5

theorem case2PortKey69_1_5 : decide (((69,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey69_1_5

theorem case2PortValue69_1_6 : case2RowOk ((69,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : Case2RowKey) = case2BEntry178.1 from rfl, case2PortBLookup178]
  decide +kernel
#print axioms case2PortValue69_1_6

theorem case2PortKey69_1_6 : decide (((69,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem178)
#print axioms case2PortKey69_1_6

theorem case2PortValue69_1_7 : case2RowOk ((69,⟨3,1,1,1,6,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,1⟩ : Case2RowKey) = case2BEntry189.1 from rfl, case2PortBLookup189]
  decide +kernel
#print axioms case2PortValue69_1_7

theorem case2PortKey69_1_7 : decide (((69,⟨3,1,1,1,6,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem189)
#print axioms case2PortKey69_1_7

theorem case2PortValues69Part1 : case2R69Part1.all case2RowOk = true := by
  simp only [case2R69Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_1_0, case2PortValue69_1_1, case2PortValue69_1_2, case2PortValue69_1_3, case2PortValue69_1_4, case2PortValue69_1_5, case2PortValue69_1_6, case2PortValue69_1_7]
#print axioms case2PortValues69Part1

theorem case2PortKeys69Part1 : case2R69Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_1_0, case2PortKey69_1_1, case2PortKey69_1_2, case2PortKey69_1_3, case2PortKey69_1_4, case2PortKey69_1_5, case2PortKey69_1_6, case2PortKey69_1_7, True.intro⟩
#print axioms case2PortKeys69Part1

theorem case2PortValue69_2_0 : case2RowOk ((69,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue69_2_0

theorem case2PortKey69_2_0 : decide (((69,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey69_2_0

theorem case2PortValue69_2_1 : case2RowOk ((69,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case2RowKey) = case2BEntry166.1 from rfl, case2PortBLookup166]
  decide +kernel
#print axioms case2PortValue69_2_1

theorem case2PortKey69_2_1 : decide (((69,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey69_2_1

theorem case2PortValue69_2_2 : case2RowOk ((69,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case2RowKey) = case2BEntry171.1 from rfl, case2PortBLookup171]
  decide +kernel
#print axioms case2PortValue69_2_2

theorem case2PortKey69_2_2 : decide (((69,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey69_2_2

theorem case2PortValue69_2_3 : case2RowOk ((69,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : Case2RowKey) = case2BEntry179.1 from rfl, case2PortBLookup179]
  decide +kernel
#print axioms case2PortValue69_2_3

theorem case2PortKey69_2_3 : decide (((69,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem179)
#print axioms case2PortKey69_2_3

theorem case2PortValue69_2_4 : case2RowOk ((69,⟨3,1,1,1,4,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,2⟩ : Case2RowKey) = case2BEntry190.1 from rfl, case2PortBLookup190]
  decide +kernel
#print axioms case2PortValue69_2_4

theorem case2PortKey69_2_4 : decide (((69,⟨3,1,1,1,4,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem190)
#print axioms case2PortKey69_2_4

theorem case2PortValue69_2_5 : case2RowOk ((69,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case2RowKey) = case2BEntry172.1 from rfl, case2PortBLookup172]
  decide +kernel
#print axioms case2PortValue69_2_5

theorem case2PortKey69_2_5 : decide (((69,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey69_2_5

theorem case2PortValue69_2_6 : case2RowOk ((69,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : Case2RowKey) = case2BEntry180.1 from rfl, case2PortBLookup180]
  decide +kernel
#print axioms case2PortValue69_2_6

theorem case2PortKey69_2_6 : decide (((69,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem180)
#print axioms case2PortKey69_2_6

theorem case2PortValue69_2_7 : case2RowOk ((69,⟨3,1,1,1,2,3⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,3⟩ : Case2RowKey) = case2BEntry191.1 from rfl, case2PortBLookup191]
  decide +kernel
#print axioms case2PortValue69_2_7

theorem case2PortKey69_2_7 : decide (((69,⟨3,1,1,1,2,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem191)
#print axioms case2PortKey69_2_7

theorem case2PortValues69Part2 : case2R69Part2.all case2RowOk = true := by
  simp only [case2R69Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_2_0, case2PortValue69_2_1, case2PortValue69_2_2, case2PortValue69_2_3, case2PortValue69_2_4, case2PortValue69_2_5, case2PortValue69_2_6, case2PortValue69_2_7]
#print axioms case2PortValues69Part2

theorem case2PortKeys69Part2 : case2R69Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_2_0, case2PortKey69_2_1, case2PortKey69_2_2, case2PortKey69_2_3, case2PortKey69_2_4, case2PortKey69_2_5, case2PortKey69_2_6, case2PortKey69_2_7, True.intro⟩
#print axioms case2PortKeys69Part2

theorem case2PortValue69_3_0 : case2RowOk ((69,⟨3,1,1,1,0,4⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,4⟩ : Case2RowKey) = case2BEntry192.1 from rfl, case2PortBLookup192]
  decide +kernel
#print axioms case2PortValue69_3_0

theorem case2PortKey69_3_0 : decide (((69,⟨3,1,1,1,0,4⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem192)
#print axioms case2PortKey69_3_0

theorem case2PortValue69_3_1 : case2RowOk ((69,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case2RowKey) = case2BEntry173.1 from rfl, case2PortBLookup173]
  decide +kernel
#print axioms case2PortValue69_3_1

theorem case2PortKey69_3_1 : decide (((69,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey69_3_1

theorem case2PortValue69_3_2 : case2RowOk ((69,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case2RowKey) = case2BEntry181.1 from rfl, case2PortBLookup181]
  decide +kernel
#print axioms case2PortValue69_3_2

theorem case2PortKey69_3_2 : decide (((69,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey69_3_2

theorem case2PortValue69_3_3 : case2RowOk ((69,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : Case2RowKey) = case2BEntry182.1 from rfl, case2PortBLookup182]
  decide +kernel
#print axioms case2PortValue69_3_3

theorem case2PortKey69_3_3 : decide (((69,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem182)
#print axioms case2PortKey69_3_3

theorem case2PortValue69_3_4 : case2RowOk ((69,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,3,0⟩ : Case2RowKey) = case2BEntry193.1 from rfl, case2PortBLookup193]
  decide +kernel
#print axioms case2PortValue69_3_4

theorem case2PortKey69_3_4 : decide (((69,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem193)
#print axioms case2PortKey69_3_4

theorem case2PortValue69_3_5 : case2RowOk ((69,⟨3,1,1,2,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,4,0⟩ : Case2RowKey) = case2BEntry194.1 from rfl, case2PortBLookup194]
  decide +kernel
#print axioms case2PortValue69_3_5

theorem case2PortKey69_3_5 : decide (((69,⟨3,1,1,2,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem194)
#print axioms case2PortKey69_3_5

theorem case2PortValue69_3_6 : case2RowOk ((69,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : Case2RowKey) = case2BEntry183.1 from rfl, case2PortBLookup183]
  decide +kernel
#print axioms case2PortValue69_3_6

theorem case2PortKey69_3_6 : decide (((69,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem183)
#print axioms case2PortKey69_3_6

theorem case2PortValue69_3_7 : case2RowOk ((69,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,1⟩ : Case2RowKey) = case2BEntry195.1 from rfl, case2PortBLookup195]
  decide +kernel
#print axioms case2PortValue69_3_7

theorem case2PortKey69_3_7 : decide (((69,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem195)
#print axioms case2PortKey69_3_7

theorem case2PortValues69Part3 : case2R69Part3.all case2RowOk = true := by
  simp only [case2R69Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_3_0, case2PortValue69_3_1, case2PortValue69_3_2, case2PortValue69_3_3, case2PortValue69_3_4, case2PortValue69_3_5, case2PortValue69_3_6, case2PortValue69_3_7]
#print axioms case2PortValues69Part3

theorem case2PortKeys69Part3 : case2R69Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_3_0, case2PortKey69_3_1, case2PortKey69_3_2, case2PortKey69_3_3, case2PortKey69_3_4, case2PortKey69_3_5, case2PortKey69_3_6, case2PortKey69_3_7, True.intro⟩
#print axioms case2PortKeys69Part3

theorem case2PortValue69_4_0 : case2RowOk ((69,⟨3,1,1,2,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,1⟩ : Case2RowKey) = case2BEntry196.1 from rfl, case2PortBLookup196]
  decide +kernel
#print axioms case2PortValue69_4_0

theorem case2PortKey69_4_0 : decide (((69,⟨3,1,1,2,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem196)
#print axioms case2PortKey69_4_0

theorem case2PortValue69_4_1 : case2RowOk ((69,⟨3,1,1,2,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,2⟩ : Case2RowKey) = case2BEntry197.1 from rfl, case2PortBLookup197]
  decide +kernel
#print axioms case2PortValue69_4_1

theorem case2PortKey69_4_1 : decide (((69,⟨3,1,1,2,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem197)
#print axioms case2PortKey69_4_1

theorem case2PortValue69_4_2 : case2RowOk ((69,⟨3,1,1,3,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,3,0,0⟩ : Case2RowKey) = case2BEntry198.1 from rfl, case2PortBLookup198]
  decide +kernel
#print axioms case2PortValue69_4_2

theorem case2PortKey69_4_2 : decide (((69,⟨3,1,1,3,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem198)
#print axioms case2PortKey69_4_2

theorem case2PortValue69_4_3 : case2RowOk ((69,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case2RowKey) = case2BEntry159.1 from rfl, case2PortBLookup159]
  decide +kernel
#print axioms case2PortValue69_4_3

theorem case2PortKey69_4_3 : decide (((69,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey69_4_3

theorem case2PortValue69_4_4 : case2RowOk ((69,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case2RowKey) = case2BEntry163.1 from rfl, case2PortBLookup163]
  decide +kernel
#print axioms case2PortValue69_4_4

theorem case2PortKey69_4_4 : decide (((69,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey69_4_4

theorem case2PortValue69_4_5 : case2RowOk ((69,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : Case2RowKey) = case2BEntry167.1 from rfl, case2PortBLookup167]
  decide +kernel
#print axioms case2PortValue69_4_5

theorem case2PortKey69_4_5 : decide (((69,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey69_4_5

theorem case2PortValue69_4_6 : case2RowOk ((69,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : Case2RowKey) = case2BEntry174.1 from rfl, case2PortBLookup174]
  decide +kernel
#print axioms case2PortValue69_4_6

theorem case2PortKey69_4_6 : decide (((69,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem174)
#print axioms case2PortKey69_4_6

theorem case2PortValue69_4_7 : case2RowOk ((69,⟨3,1,2,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,0⟩ : Case2RowKey) = case2BEntry184.1 from rfl, case2PortBLookup184]
  decide +kernel
#print axioms case2PortValue69_4_7

theorem case2PortKey69_4_7 : decide (((69,⟨3,1,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem184)
#print axioms case2PortKey69_4_7

theorem case2PortValues69Part4 : case2R69Part4.all case2RowOk = true := by
  simp only [case2R69Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_4_0, case2PortValue69_4_1, case2PortValue69_4_2, case2PortValue69_4_3, case2PortValue69_4_4, case2PortValue69_4_5, case2PortValue69_4_6, case2PortValue69_4_7]
#print axioms case2PortValues69Part4

theorem case2PortKeys69Part4 : case2R69Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_4_0, case2PortKey69_4_1, case2PortKey69_4_2, case2PortKey69_4_3, case2PortKey69_4_4, case2PortKey69_4_5, case2PortKey69_4_6, case2PortKey69_4_7, True.intro⟩
#print axioms case2PortKeys69Part4

theorem case2PortValue69_5_0 : case2RowOk ((69,⟨3,1,2,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,5,0⟩ : Case2RowKey) = case2BEntry199.1 from rfl, case2PortBLookup199]
  decide +kernel
#print axioms case2PortValue69_5_0

theorem case2PortKey69_5_0 : decide (((69,⟨3,1,2,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem199)
#print axioms case2PortKey69_5_0

theorem case2PortValue69_5_1 : case2RowOk ((69,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : Case2RowKey) = case2BEntry168.1 from rfl, case2PortBLookup168]
  decide +kernel
#print axioms case2PortValue69_5_1

theorem case2PortKey69_5_1 : decide (((69,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey69_5_1

theorem case2PortValue69_5_2 : case2RowOk ((69,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : Case2RowKey) = case2BEntry175.1 from rfl, case2PortBLookup175]
  decide +kernel
#print axioms case2PortValue69_5_2

theorem case2PortKey69_5_2 : decide (((69,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem175)
#print axioms case2PortKey69_5_2

theorem case2PortValue69_5_3 : case2RowOk ((69,⟨3,1,2,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,1⟩ : Case2RowKey) = case2BEntry185.1 from rfl, case2PortBLookup185]
  decide +kernel
#print axioms case2PortValue69_5_3

theorem case2PortKey69_5_3 : decide (((69,⟨3,1,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem185)
#print axioms case2PortKey69_5_3

theorem case2PortValue69_5_4 : case2RowOk ((69,⟨3,1,2,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,1⟩ : Case2RowKey) = case2BEntry200.1 from rfl, case2PortBLookup200]
  decide +kernel
#print axioms case2PortValue69_5_4

theorem case2PortKey69_5_4 : decide (((69,⟨3,1,2,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem200)
#print axioms case2PortKey69_5_4

theorem case2PortValue69_5_5 : case2RowOk ((69,⟨3,1,2,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,2⟩ : Case2RowKey) = case2BEntry186.1 from rfl, case2PortBLookup186]
  decide +kernel
#print axioms case2PortValue69_5_5

theorem case2PortKey69_5_5 : decide (((69,⟨3,1,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem186)
#print axioms case2PortKey69_5_5

theorem case2PortValue69_5_6 : case2RowOk ((69,⟨3,1,2,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,2⟩ : Case2RowKey) = case2BEntry201.1 from rfl, case2PortBLookup201]
  decide +kernel
#print axioms case2PortValue69_5_6

theorem case2PortKey69_5_6 : decide (((69,⟨3,1,2,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem201)
#print axioms case2PortKey69_5_6

theorem case2PortValue69_5_7 : case2RowOk ((69,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : Case2RowKey) = case2BEntry176.1 from rfl, case2PortBLookup176]
  decide +kernel
#print axioms case2PortValue69_5_7

theorem case2PortKey69_5_7 : decide (((69,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem176)
#print axioms case2PortKey69_5_7

theorem case2PortValues69Part5 : case2R69Part5.all case2RowOk = true := by
  simp only [case2R69Part5, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_5_0, case2PortValue69_5_1, case2PortValue69_5_2, case2PortValue69_5_3, case2PortValue69_5_4, case2PortValue69_5_5, case2PortValue69_5_6, case2PortValue69_5_7]
#print axioms case2PortValues69Part5

theorem case2PortKeys69Part5 : case2R69Part5.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_5_0, case2PortKey69_5_1, case2PortKey69_5_2, case2PortKey69_5_3, case2PortKey69_5_4, case2PortKey69_5_5, case2PortKey69_5_6, case2PortKey69_5_7, True.intro⟩
#print axioms case2PortKeys69Part5

theorem case2PortValue69_6_0 : case2RowOk ((69,⟨3,1,3,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,0⟩ : Case2RowKey) = case2BEntry187.1 from rfl, case2PortBLookup187]
  decide +kernel
#print axioms case2PortValue69_6_0

theorem case2PortKey69_6_0 : decide (((69,⟨3,1,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem187)
#print axioms case2PortKey69_6_0

theorem case2PortValue69_6_1 : case2RowOk ((69,⟨3,1,3,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,2,0⟩ : Case2RowKey) = case2BEntry202.1 from rfl, case2PortBLookup202]
  decide +kernel
#print axioms case2PortValue69_6_1

theorem case2PortKey69_6_1 : decide (((69,⟨3,1,3,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem202)
#print axioms case2PortKey69_6_1

theorem case2PortValue69_6_2 : case2RowOk ((69,⟨3,1,3,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,1⟩ : Case2RowKey) = case2BEntry203.1 from rfl, case2PortBLookup203]
  decide +kernel
#print axioms case2PortValue69_6_2

theorem case2PortKey69_6_2 : decide (((69,⟨3,1,3,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem203)
#print axioms case2PortKey69_6_2

theorem case2PortValues69Part6 : case2R69Part6.all case2RowOk = true := by
  simp only [case2R69Part6, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_6_0, case2PortValue69_6_1, case2PortValue69_6_2]
#print axioms case2PortValues69Part6

theorem case2PortKeys69Part6 : case2R69Part6.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_6_0, case2PortKey69_6_1, case2PortKey69_6_2, True.intro⟩
#print axioms case2PortKeys69Part6

theorem case2PortValues69 : case2R69.all case2RowOk = true := by
  simp only [case2R69, List.all_append, Bool.true_and, case2PortValues69Part0, case2PortValues69Part1, case2PortValues69Part2, case2PortValues69Part3, case2PortValues69Part4, case2PortValues69Part5, case2PortValues69Part6]
#print axioms case2PortValues69

theorem case2PortKeys69 : case2R69.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69, List.all_append, Bool.true_and, case2PortKeys69Part0, case2PortKeys69Part1, case2PortKeys69Part2, case2PortKeys69Part3, case2PortKeys69Part4, case2PortKeys69Part5, case2PortKeys69Part6]
#print axioms case2PortKeys69

end Conjectures.Erdos.P931.FourThree
