module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue73_0_0 : firstRowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : FirstRowKey) = firstBEntry110.1 from rfl, firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue73_0_0

theorem firstPortKey73_0_0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey73_0_0

theorem firstPortValue73_0_1 : firstRowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue73_0_1

theorem firstPortKey73_0_1 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey73_0_1

theorem firstPortValue73_0_2 : firstRowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue73_0_2

theorem firstPortKey73_0_2 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey73_0_2

theorem firstPortValue73_0_3 : firstRowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue73_0_3

theorem firstPortKey73_0_3 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey73_0_3

theorem firstPortValue73_0_4 : firstRowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue73_0_4

theorem firstPortKey73_0_4 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey73_0_4

theorem firstPortValue73_0_5 : firstRowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue73_0_5

theorem firstPortKey73_0_5 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey73_0_5

theorem firstPortValue73_0_6 : firstRowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue73_0_6

theorem firstPortKey73_0_6 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey73_0_6

theorem firstPortValue73_0_7 : firstRowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue73_0_7

theorem firstPortKey73_0_7 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey73_0_7

theorem firstPortValues73Part0 : firstR73Part0.all firstRowOk = true := by
  simp only [firstR73Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue73_0_0, firstPortValue73_0_1, firstPortValue73_0_2, firstPortValue73_0_3, firstPortValue73_0_4, firstPortValue73_0_5, firstPortValue73_0_6, firstPortValue73_0_7]
#print axioms firstPortValues73Part0

theorem firstPortKeys73Part0 : firstR73Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey73_0_0, firstPortKey73_0_1, firstPortKey73_0_2, firstPortKey73_0_3, firstPortKey73_0_4, firstPortKey73_0_5, firstPortKey73_0_6, firstPortKey73_0_7, True.intro⟩
#print axioms firstPortKeys73Part0

theorem firstPortValue73_1_0 : firstRowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue73_1_0

theorem firstPortKey73_1_0 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey73_1_0

theorem firstPortValue73_1_1 : firstRowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue73_1_1

theorem firstPortKey73_1_1 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey73_1_1

theorem firstPortValue73_1_2 : firstRowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue73_1_2

theorem firstPortKey73_1_2 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey73_1_2

theorem firstPortValue73_1_3 : firstRowOk ((73,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue73_1_3

theorem firstPortKey73_1_3 : decide (((73,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey73_1_3

theorem firstPortValues73Part1 : firstR73Part1.all firstRowOk = true := by
  simp only [firstR73Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue73_1_0, firstPortValue73_1_1, firstPortValue73_1_2, firstPortValue73_1_3]
#print axioms firstPortValues73Part1

theorem firstPortKeys73Part1 : firstR73Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey73_1_0, firstPortKey73_1_1, firstPortKey73_1_2, firstPortKey73_1_3, True.intro⟩
#print axioms firstPortKeys73Part1

theorem firstPortValues73 : firstR73.all firstRowOk = true := by
  simp only [firstR73, List.all_append, Bool.true_and, firstPortValues73Part0, firstPortValues73Part1]
#print axioms firstPortValues73

theorem firstPortKeys73 : firstR73.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73, List.all_append, Bool.true_and, firstPortKeys73Part0, firstPortKeys73Part1]
#print axioms firstPortKeys73

end Conjectures.Erdos.P931.FourThree
