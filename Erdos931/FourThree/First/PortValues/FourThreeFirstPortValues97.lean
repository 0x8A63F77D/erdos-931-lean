module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue97_0_0 : firstRowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue97_0_0

theorem firstPortKey97_0_0 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey97_0_0

theorem firstPortValue97_0_1 : firstRowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue97_0_1

theorem firstPortKey97_0_1 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey97_0_1

theorem firstPortValue97_0_2 : firstRowOk ((97,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue97_0_2

theorem firstPortKey97_0_2 : decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey97_0_2

theorem firstPortValue97_0_3 : firstRowOk ((97,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue97_0_3

theorem firstPortKey97_0_3 : decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey97_0_3

theorem firstPortValue97_0_4 : firstRowOk ((97,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue97_0_4

theorem firstPortKey97_0_4 : decide (((97,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey97_0_4

theorem firstPortValue97_0_5 : firstRowOk ((97,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue97_0_5

theorem firstPortKey97_0_5 : decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey97_0_5

theorem firstPortValue97_0_6 : firstRowOk ((97,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue97_0_6

theorem firstPortKey97_0_6 : decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey97_0_6

theorem firstPortValue97_0_7 : firstRowOk ((97,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue97_0_7

theorem firstPortKey97_0_7 : decide (((97,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey97_0_7

theorem firstPortValues97Part0 : firstR97Part0.all firstRowOk = true := by
  simp only [firstR97Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue97_0_0, firstPortValue97_0_1, firstPortValue97_0_2, firstPortValue97_0_3, firstPortValue97_0_4, firstPortValue97_0_5, firstPortValue97_0_6, firstPortValue97_0_7]
#print axioms firstPortValues97Part0

theorem firstPortKeys97Part0 : firstR97Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR97Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey97_0_0, firstPortKey97_0_1, firstPortKey97_0_2, firstPortKey97_0_3, firstPortKey97_0_4, firstPortKey97_0_5, firstPortKey97_0_6, firstPortKey97_0_7, True.intro⟩
#print axioms firstPortKeys97Part0

theorem firstPortValue97_1_0 : firstRowOk ((97,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue97_1_0

theorem firstPortKey97_1_0 : decide (((97,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey97_1_0

theorem firstPortValue97_1_1 : firstRowOk ((97,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue97_1_1

theorem firstPortKey97_1_1 : decide (((97,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey97_1_1

theorem firstPortValues97Part1 : firstR97Part1.all firstRowOk = true := by
  simp only [firstR97Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue97_1_0, firstPortValue97_1_1]
#print axioms firstPortValues97Part1

theorem firstPortKeys97Part1 : firstR97Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR97Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey97_1_0, firstPortKey97_1_1, True.intro⟩
#print axioms firstPortKeys97Part1

theorem firstPortValues97 : firstR97.all firstRowOk = true := by
  simp only [firstR97, List.all_append, Bool.true_and, firstPortValues97Part0, firstPortValues97Part1]
#print axioms firstPortValues97

theorem firstPortKeys97 : firstR97.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR97, List.all_append, Bool.true_and, firstPortKeys97Part0, firstPortKeys97Part1]
#print axioms firstPortKeys97

end Conjectures.Erdos.P931.FourThree
