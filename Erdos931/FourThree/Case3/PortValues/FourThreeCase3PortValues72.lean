module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue72_0_0 : case3RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue72_0_0

theorem case3PortKey72_0_0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey72_0_0

theorem case3PortValue72_0_1 : case3RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue72_0_1

theorem case3PortKey72_0_1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey72_0_1

theorem case3PortValue72_0_2 : case3RowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue72_0_2

theorem case3PortKey72_0_2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey72_0_2

theorem case3PortValue72_0_3 : case3RowOk ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue72_0_3

theorem case3PortKey72_0_3 : decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey72_0_3

theorem case3PortValue72_0_4 : case3RowOk ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case3RowKey) = case3BEntry142.1 from rfl, case3PortBLookup142]
  decide +kernel
#print axioms case3PortValue72_0_4

theorem case3PortKey72_0_4 : decide (((72,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey72_0_4

theorem case3PortValue72_0_5 : case3RowOk ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,0⟩ : Case3RowKey) = case3BEntry143.1 from rfl, case3PortBLookup143]
  decide +kernel
#print axioms case3PortValue72_0_5

theorem case3PortKey72_0_5 : decide (((72,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey72_0_5

theorem case3PortValue72_0_6 : case3RowOk ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,6,0⟩ : Case3RowKey) = case3BEntry144.1 from rfl, case3PortBLookup144]
  decide +kernel
#print axioms case3PortValue72_0_6

theorem case3PortKey72_0_6 : decide (((72,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey72_0_6

theorem case3PortValue72_0_7 : case3RowOk ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,7,0⟩ : Case3RowKey) = case3BEntry145.1 from rfl, case3PortBLookup145]
  decide +kernel
#print axioms case3PortValue72_0_7

theorem case3PortKey72_0_7 : decide (((72,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey72_0_7

theorem case3PortValues72Part0 : case3R72Part0.all case3RowOk = true := by
  simp only [case3R72Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_0_0, case3PortValue72_0_1, case3PortValue72_0_2, case3PortValue72_0_3, case3PortValue72_0_4, case3PortValue72_0_5, case3PortValue72_0_6, case3PortValue72_0_7]
#print axioms case3PortValues72Part0

theorem case3PortKeys72Part0 : case3R72Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_0_0, case3PortKey72_0_1, case3PortKey72_0_2, case3PortKey72_0_3, case3PortKey72_0_4, case3PortKey72_0_5, case3PortKey72_0_6, case3PortKey72_0_7, True.intro⟩
#print axioms case3PortKeys72Part0

theorem case3PortValue72_1_0 : case3RowOk ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,8,0⟩ : Case3RowKey) = case3BEntry146.1 from rfl, case3PortBLookup146]
  decide +kernel
#print axioms case3PortValue72_1_0

theorem case3PortKey72_1_0 : decide (((72,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem146)
#print axioms case3PortKey72_1_0

theorem case3PortValue72_1_1 : case3RowOk ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,9,0⟩ : Case3RowKey) = case3BEntry147.1 from rfl, case3PortBLookup147]
  decide +kernel
#print axioms case3PortValue72_1_1

theorem case3PortKey72_1_1 : decide (((72,⟨3,0,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem147)
#print axioms case3PortKey72_1_1

theorem case3PortValue72_1_2 : case3RowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue72_1_2

theorem case3PortKey72_1_2 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey72_1_2

theorem case3PortValue72_1_3 : case3RowOk ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue72_1_3

theorem case3PortKey72_1_3 : decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey72_1_3

theorem case3PortValue72_1_4 : case3RowOk ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case3RowKey) = case3BEntry151.1 from rfl, case3PortBLookup151]
  decide +kernel
#print axioms case3PortValue72_1_4

theorem case3PortKey72_1_4 : decide (((72,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey72_1_4

theorem case3PortValue72_1_5 : case3RowOk ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,1⟩ : Case3RowKey) = case3BEntry152.1 from rfl, case3PortBLookup152]
  decide +kernel
#print axioms case3PortValue72_1_5

theorem case3PortKey72_1_5 : decide (((72,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey72_1_5

theorem case3PortValue72_1_6 : case3RowOk ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,1⟩ : Case3RowKey) = case3BEntry153.1 from rfl, case3PortBLookup153]
  decide +kernel
#print axioms case3PortValue72_1_6

theorem case3PortKey72_1_6 : decide (((72,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey72_1_6

theorem case3PortValue72_1_7 : case3RowOk ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,1⟩ : Case3RowKey) = case3BEntry154.1 from rfl, case3PortBLookup154]
  decide +kernel
#print axioms case3PortValue72_1_7

theorem case3PortKey72_1_7 : decide (((72,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey72_1_7

theorem case3PortValues72Part1 : case3R72Part1.all case3RowOk = true := by
  simp only [case3R72Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_1_0, case3PortValue72_1_1, case3PortValue72_1_2, case3PortValue72_1_3, case3PortValue72_1_4, case3PortValue72_1_5, case3PortValue72_1_6, case3PortValue72_1_7]
#print axioms case3PortValues72Part1

theorem case3PortKeys72Part1 : case3R72Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_1_0, case3PortKey72_1_1, case3PortKey72_1_2, case3PortKey72_1_3, case3PortKey72_1_4, case3PortKey72_1_5, case3PortKey72_1_6, case3PortKey72_1_7, True.intro⟩
#print axioms case3PortKeys72Part1

theorem case3PortValue72_2_0 : case3RowOk ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,6,1⟩ : Case3RowKey) = case3BEntry155.1 from rfl, case3PortBLookup155]
  decide +kernel
#print axioms case3PortValue72_2_0

theorem case3PortKey72_2_0 : decide (((72,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem155)
#print axioms case3PortKey72_2_0

theorem case3PortValue72_2_1 : case3RowOk ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,7,1⟩ : Case3RowKey) = case3BEntry156.1 from rfl, case3PortBLookup156]
  decide +kernel
#print axioms case3PortValue72_2_1

theorem case3PortKey72_2_1 : decide (((72,⟨3,0,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem156)
#print axioms case3PortKey72_2_1

theorem case3PortValue72_2_2 : case3RowOk ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case3RowKey) = case3BEntry158.1 from rfl, case3PortBLookup158]
  decide +kernel
#print axioms case3PortValue72_2_2

theorem case3PortKey72_2_2 : decide (((72,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey72_2_2

theorem case3PortValue72_2_3 : case3RowOk ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,2⟩ : Case3RowKey) = case3BEntry159.1 from rfl, case3PortBLookup159]
  decide +kernel
#print axioms case3PortValue72_2_3

theorem case3PortKey72_2_3 : decide (((72,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey72_2_3

theorem case3PortValue72_2_4 : case3RowOk ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,2⟩ : Case3RowKey) = case3BEntry160.1 from rfl, case3PortBLookup160]
  decide +kernel
#print axioms case3PortValue72_2_4

theorem case3PortKey72_2_4 : decide (((72,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey72_2_4

theorem case3PortValue72_2_5 : case3RowOk ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,2⟩ : Case3RowKey) = case3BEntry161.1 from rfl, case3PortBLookup161]
  decide +kernel
#print axioms case3PortValue72_2_5

theorem case3PortKey72_2_5 : decide (((72,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey72_2_5

theorem case3PortValue72_2_6 : case3RowOk ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,2⟩ : Case3RowKey) = case3BEntry162.1 from rfl, case3PortBLookup162]
  decide +kernel
#print axioms case3PortValue72_2_6

theorem case3PortKey72_2_6 : decide (((72,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem162)
#print axioms case3PortKey72_2_6

theorem case3PortValue72_2_7 : case3RowOk ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,2⟩ : Case3RowKey) = case3BEntry163.1 from rfl, case3PortBLookup163]
  decide +kernel
#print axioms case3PortValue72_2_7

theorem case3PortKey72_2_7 : decide (((72,⟨3,0,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem163)
#print axioms case3PortKey72_2_7

theorem case3PortValues72Part2 : case3R72Part2.all case3RowOk = true := by
  simp only [case3R72Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_2_0, case3PortValue72_2_1, case3PortValue72_2_2, case3PortValue72_2_3, case3PortValue72_2_4, case3PortValue72_2_5, case3PortValue72_2_6, case3PortValue72_2_7]
#print axioms case3PortValues72Part2

theorem case3PortKeys72Part2 : case3R72Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_2_0, case3PortKey72_2_1, case3PortKey72_2_2, case3PortKey72_2_3, case3PortKey72_2_4, case3PortKey72_2_5, case3PortKey72_2_6, case3PortKey72_2_7, True.intro⟩
#print axioms case3PortKeys72Part2

theorem case3PortValue72_3_0 : case3RowOk ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,3⟩ : Case3RowKey) = case3BEntry165.1 from rfl, case3PortBLookup165]
  decide +kernel
#print axioms case3PortValue72_3_0

theorem case3PortKey72_3_0 : decide (((72,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey72_3_0

theorem case3PortValue72_3_1 : case3RowOk ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,3⟩ : Case3RowKey) = case3BEntry166.1 from rfl, case3PortBLookup166]
  decide +kernel
#print axioms case3PortValue72_3_1

theorem case3PortKey72_3_1 : decide (((72,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey72_3_1

theorem case3PortValue72_3_2 : case3RowOk ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,3⟩ : Case3RowKey) = case3BEntry167.1 from rfl, case3PortBLookup167]
  decide +kernel
#print axioms case3PortValue72_3_2

theorem case3PortKey72_3_2 : decide (((72,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem167)
#print axioms case3PortKey72_3_2

theorem case3PortValue72_3_3 : case3RowOk ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,3⟩ : Case3RowKey) = case3BEntry168.1 from rfl, case3PortBLookup168]
  decide +kernel
#print axioms case3PortValue72_3_3

theorem case3PortKey72_3_3 : decide (((72,⟨3,0,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem168)
#print axioms case3PortKey72_3_3

theorem case3PortValue72_3_4 : case3RowOk ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,4⟩ : Case3RowKey) = case3BEntry170.1 from rfl, case3PortBLookup170]
  decide +kernel
#print axioms case3PortValue72_3_4

theorem case3PortKey72_3_4 : decide (((72,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem170)
#print axioms case3PortKey72_3_4

theorem case3PortValue72_3_5 : case3RowOk ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,4⟩ : Case3RowKey) = case3BEntry171.1 from rfl, case3PortBLookup171]
  decide +kernel
#print axioms case3PortValue72_3_5

theorem case3PortKey72_3_5 : decide (((72,⟨3,0,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem171)
#print axioms case3PortKey72_3_5

theorem case3PortValue72_3_6 : case3RowOk ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,0⟩ : Case3RowKey) = case3BEntry174.1 from rfl, case3PortBLookup174]
  decide +kernel
#print axioms case3PortValue72_3_6

theorem case3PortKey72_3_6 : decide (((72,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey72_3_6

theorem case3PortValue72_3_7 : case3RowOk ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,1,0⟩ : Case3RowKey) = case3BEntry175.1 from rfl, case3PortBLookup175]
  decide +kernel
#print axioms case3PortValue72_3_7

theorem case3PortKey72_3_7 : decide (((72,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem175)
#print axioms case3PortKey72_3_7

theorem case3PortValues72Part3 : case3R72Part3.all case3RowOk = true := by
  simp only [case3R72Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_3_0, case3PortValue72_3_1, case3PortValue72_3_2, case3PortValue72_3_3, case3PortValue72_3_4, case3PortValue72_3_5, case3PortValue72_3_6, case3PortValue72_3_7]
#print axioms case3PortValues72Part3

theorem case3PortKeys72Part3 : case3R72Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_3_0, case3PortKey72_3_1, case3PortKey72_3_2, case3PortKey72_3_3, case3PortKey72_3_4, case3PortKey72_3_5, case3PortKey72_3_6, case3PortKey72_3_7, True.intro⟩
#print axioms case3PortKeys72Part3

theorem case3PortValue72_4_0 : case3RowOk ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,2,0⟩ : Case3RowKey) = case3BEntry176.1 from rfl, case3PortBLookup176]
  decide +kernel
#print axioms case3PortValue72_4_0

theorem case3PortKey72_4_0 : decide (((72,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem176)
#print axioms case3PortKey72_4_0

theorem case3PortValue72_4_1 : case3RowOk ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,3,0⟩ : Case3RowKey) = case3BEntry177.1 from rfl, case3PortBLookup177]
  decide +kernel
#print axioms case3PortValue72_4_1

theorem case3PortKey72_4_1 : decide (((72,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem177)
#print axioms case3PortKey72_4_1

theorem case3PortValue72_4_2 : case3RowOk ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,4,0⟩ : Case3RowKey) = case3BEntry178.1 from rfl, case3PortBLookup178]
  decide +kernel
#print axioms case3PortValue72_4_2

theorem case3PortKey72_4_2 : decide (((72,⟨3,0,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem178)
#print axioms case3PortKey72_4_2

theorem case3PortValue72_4_3 : case3RowOk ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,1⟩ : Case3RowKey) = case3BEntry180.1 from rfl, case3PortBLookup180]
  decide +kernel
#print axioms case3PortValue72_4_3

theorem case3PortKey72_4_3 : decide (((72,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem180)
#print axioms case3PortKey72_4_3

theorem case3PortValue72_4_4 : case3RowOk ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,1,1⟩ : Case3RowKey) = case3BEntry181.1 from rfl, case3PortBLookup181]
  decide +kernel
#print axioms case3PortValue72_4_4

theorem case3PortKey72_4_4 : decide (((72,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem181)
#print axioms case3PortKey72_4_4

theorem case3PortValue72_4_5 : case3RowOk ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,2,1⟩ : Case3RowKey) = case3BEntry182.1 from rfl, case3PortBLookup182]
  decide +kernel
#print axioms case3PortValue72_4_5

theorem case3PortKey72_4_5 : decide (((72,⟨3,0,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem182)
#print axioms case3PortKey72_4_5

theorem case3PortValue72_4_6 : case3RowOk ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,2⟩ : Case3RowKey) = case3BEntry184.1 from rfl, case3PortBLookup184]
  decide +kernel
#print axioms case3PortValue72_4_6

theorem case3PortKey72_4_6 : decide (((72,⟨3,0,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem184)
#print axioms case3PortKey72_4_6

theorem case3PortValue72_4_7 : case3RowOk ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : Case3RowKey) = case3BEntry187.1 from rfl, case3PortBLookup187]
  decide +kernel
#print axioms case3PortValue72_4_7

theorem case3PortKey72_4_7 : decide (((72,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey72_4_7

theorem case3PortValues72Part4 : case3R72Part4.all case3RowOk = true := by
  simp only [case3R72Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_4_0, case3PortValue72_4_1, case3PortValue72_4_2, case3PortValue72_4_3, case3PortValue72_4_4, case3PortValue72_4_5, case3PortValue72_4_6, case3PortValue72_4_7]
#print axioms case3PortValues72Part4

theorem case3PortKeys72Part4 : case3R72Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_4_0, case3PortKey72_4_1, case3PortKey72_4_2, case3PortKey72_4_3, case3PortKey72_4_4, case3PortKey72_4_5, case3PortKey72_4_6, case3PortKey72_4_7, True.intro⟩
#print axioms case3PortKeys72Part4

theorem case3PortValue72_5_0 : case3RowOk ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,0⟩ : Case3RowKey) = case3BEntry188.1 from rfl, case3PortBLookup188]
  decide +kernel
#print axioms case3PortValue72_5_0

theorem case3PortKey72_5_0 : decide (((72,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem188)
#print axioms case3PortKey72_5_0

theorem case3PortValue72_5_1 : case3RowOk ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,2,0⟩ : Case3RowKey) = case3BEntry189.1 from rfl, case3PortBLookup189]
  decide +kernel
#print axioms case3PortValue72_5_1

theorem case3PortKey72_5_1 : decide (((72,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem189)
#print axioms case3PortKey72_5_1

theorem case3PortValue72_5_2 : case3RowOk ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,3,0⟩ : Case3RowKey) = case3BEntry190.1 from rfl, case3PortBLookup190]
  decide +kernel
#print axioms case3PortValue72_5_2

theorem case3PortKey72_5_2 : decide (((72,⟨3,0,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem190)
#print axioms case3PortKey72_5_2

theorem case3PortValue72_5_3 : case3RowOk ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,4,0⟩ : Case3RowKey) = case3BEntry191.1 from rfl, case3PortBLookup191]
  decide +kernel
#print axioms case3PortValue72_5_3

theorem case3PortKey72_5_3 : decide (((72,⟨3,0,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem191)
#print axioms case3PortKey72_5_3

theorem case3PortValue72_5_4 : case3RowOk ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,1⟩ : Case3RowKey) = case3BEntry194.1 from rfl, case3PortBLookup194]
  decide +kernel
#print axioms case3PortValue72_5_4

theorem case3PortKey72_5_4 : decide (((72,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem194)
#print axioms case3PortKey72_5_4

theorem case3PortValue72_5_5 : case3RowOk ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,1⟩ : Case3RowKey) = case3BEntry195.1 from rfl, case3PortBLookup195]
  decide +kernel
#print axioms case3PortValue72_5_5

theorem case3PortKey72_5_5 : decide (((72,⟨3,0,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem195)
#print axioms case3PortKey72_5_5

theorem case3PortValue72_5_6 : case3RowOk ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,2,1⟩ : Case3RowKey) = case3BEntry196.1 from rfl, case3PortBLookup196]
  decide +kernel
#print axioms case3PortValue72_5_6

theorem case3PortKey72_5_6 : decide (((72,⟨3,0,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem196)
#print axioms case3PortKey72_5_6

theorem case3PortValue72_5_7 : case3RowOk ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,2⟩ : Case3RowKey) = case3BEntry199.1 from rfl, case3PortBLookup199]
  decide +kernel
#print axioms case3PortValue72_5_7

theorem case3PortKey72_5_7 : decide (((72,⟨3,0,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem199)
#print axioms case3PortKey72_5_7

theorem case3PortValues72Part5 : case3R72Part5.all case3RowOk = true := by
  simp only [case3R72Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_5_0, case3PortValue72_5_1, case3PortValue72_5_2, case3PortValue72_5_3, case3PortValue72_5_4, case3PortValue72_5_5, case3PortValue72_5_6, case3PortValue72_5_7]
#print axioms case3PortValues72Part5

theorem case3PortKeys72Part5 : case3R72Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_5_0, case3PortKey72_5_1, case3PortKey72_5_2, case3PortKey72_5_3, case3PortKey72_5_4, case3PortKey72_5_5, case3PortKey72_5_6, case3PortKey72_5_7, True.intro⟩
#print axioms case3PortKeys72Part5

theorem case3PortValue72_6_0 : case3RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue72_6_0

theorem case3PortKey72_6_0 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey72_6_0

theorem case3PortValue72_6_1 : case3RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue72_6_1

theorem case3PortKey72_6_1 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey72_6_1

theorem case3PortValue72_6_2 : case3RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue72_6_2

theorem case3PortKey72_6_2 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey72_6_2

theorem case3PortValue72_6_3 : case3RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue72_6_3

theorem case3PortKey72_6_3 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey72_6_3

theorem case3PortValue72_6_4 : case3RowOk ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue72_6_4

theorem case3PortKey72_6_4 : decide (((72,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey72_6_4

theorem case3PortValue72_6_5 : case3RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue72_6_5

theorem case3PortKey72_6_5 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey72_6_5

theorem case3PortValue72_6_6 : case3RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue72_6_6

theorem case3PortKey72_6_6 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey72_6_6

theorem case3PortValue72_6_7 : case3RowOk ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue72_6_7

theorem case3PortKey72_6_7 : decide (((72,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey72_6_7

theorem case3PortValues72Part6 : case3R72Part6.all case3RowOk = true := by
  simp only [case3R72Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_6_0, case3PortValue72_6_1, case3PortValue72_6_2, case3PortValue72_6_3, case3PortValue72_6_4, case3PortValue72_6_5, case3PortValue72_6_6, case3PortValue72_6_7]
#print axioms case3PortValues72Part6

theorem case3PortKeys72Part6 : case3R72Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_6_0, case3PortKey72_6_1, case3PortKey72_6_2, case3PortKey72_6_3, case3PortKey72_6_4, case3PortKey72_6_5, case3PortKey72_6_6, case3PortKey72_6_7, True.intro⟩
#print axioms case3PortKeys72Part6

theorem case3PortValue72_7_0 : case3RowOk ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue72_7_0

theorem case3PortKey72_7_0 : decide (((72,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey72_7_0

theorem case3PortValues72Part7 : case3R72Part7.all case3RowOk = true := by
  simp only [case3R72Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_7_0]
#print axioms case3PortValues72Part7

theorem case3PortKeys72Part7 : case3R72Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_7_0, True.intro⟩
#print axioms case3PortKeys72Part7

theorem case3PortValues72 : case3R72.all case3RowOk = true := by
  simp only [case3R72, List.all_append, Bool.true_and, case3PortValues72Part0, case3PortValues72Part1, case3PortValues72Part2, case3PortValues72Part3, case3PortValues72Part4, case3PortValues72Part5, case3PortValues72Part6, case3PortValues72Part7]
#print axioms case3PortValues72

theorem case3PortKeys72 : case3R72.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72, List.all_append, Bool.true_and, case3PortKeys72Part0, case3PortKeys72Part1, case3PortKeys72Part2, case3PortKeys72Part3, case3PortKeys72Part4, case3PortKeys72Part5, case3PortKeys72Part6, case3PortKeys72Part7]
#print axioms case3PortKeys72

end Conjectures.Erdos.P931.FourThree
