module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue90_0_0 : firstRowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue90_0_0

theorem firstPortKey90_0_0 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey90_0_0

theorem firstPortValue90_0_1 : firstRowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue90_0_1

theorem firstPortKey90_0_1 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey90_0_1

theorem firstPortValue90_0_2 : firstRowOk ((90,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue90_0_2

theorem firstPortKey90_0_2 : decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey90_0_2

theorem firstPortValue90_0_3 : firstRowOk ((90,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue90_0_3

theorem firstPortKey90_0_3 : decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey90_0_3

theorem firstPortValue90_0_4 : firstRowOk ((90,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue90_0_4

theorem firstPortKey90_0_4 : decide (((90,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey90_0_4

theorem firstPortValue90_0_5 : firstRowOk ((90,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue90_0_5

theorem firstPortKey90_0_5 : decide (((90,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey90_0_5

theorem firstPortValue90_0_6 : firstRowOk ((90,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue90_0_6

theorem firstPortKey90_0_6 : decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey90_0_6

theorem firstPortValue90_0_7 : firstRowOk ((90,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue90_0_7

theorem firstPortKey90_0_7 : decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey90_0_7

theorem firstPortValues90Part0 : firstR90Part0.all firstRowOk = true := by
  simp only [firstR90Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue90_0_0, firstPortValue90_0_1, firstPortValue90_0_2, firstPortValue90_0_3, firstPortValue90_0_4, firstPortValue90_0_5, firstPortValue90_0_6, firstPortValue90_0_7]
#print axioms firstPortValues90Part0

theorem firstPortKeys90Part0 : firstR90Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR90Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey90_0_0, firstPortKey90_0_1, firstPortKey90_0_2, firstPortKey90_0_3, firstPortKey90_0_4, firstPortKey90_0_5, firstPortKey90_0_6, firstPortKey90_0_7, True.intro⟩
#print axioms firstPortKeys90Part0

theorem firstPortValue90_1_0 : firstRowOk ((90,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue90_1_0

theorem firstPortKey90_1_0 : decide (((90,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey90_1_0

theorem firstPortValue90_1_1 : firstRowOk ((90,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue90_1_1

theorem firstPortKey90_1_1 : decide (((90,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey90_1_1

theorem firstPortValue90_1_2 : firstRowOk ((90,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue90_1_2

theorem firstPortKey90_1_2 : decide (((90,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey90_1_2

theorem firstPortValue90_1_3 : firstRowOk ((90,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue90_1_3

theorem firstPortKey90_1_3 : decide (((90,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey90_1_3

theorem firstPortValue90_1_4 : firstRowOk ((90,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue90_1_4

theorem firstPortKey90_1_4 : decide (((90,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey90_1_4

theorem firstPortValue90_1_5 : firstRowOk ((90,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : FirstRowKey) = firstBEntry189.1 from rfl, firstPortBLookup189]
  decide +kernel
#print axioms firstPortValue90_1_5

theorem firstPortKey90_1_5 : decide (((90,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey90_1_5

theorem firstPortValue90_1_6 : firstRowOk ((90,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue90_1_6

theorem firstPortKey90_1_6 : decide (((90,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey90_1_6

theorem firstPortValues90Part1 : firstR90Part1.all firstRowOk = true := by
  simp only [firstR90Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue90_1_0, firstPortValue90_1_1, firstPortValue90_1_2, firstPortValue90_1_3, firstPortValue90_1_4, firstPortValue90_1_5, firstPortValue90_1_6]
#print axioms firstPortValues90Part1

theorem firstPortKeys90Part1 : firstR90Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR90Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey90_1_0, firstPortKey90_1_1, firstPortKey90_1_2, firstPortKey90_1_3, firstPortKey90_1_4, firstPortKey90_1_5, firstPortKey90_1_6, True.intro⟩
#print axioms firstPortKeys90Part1

theorem firstPortValues90 : firstR90.all firstRowOk = true := by
  simp only [firstR90, List.all_append, Bool.true_and, firstPortValues90Part0, firstPortValues90Part1]
#print axioms firstPortValues90

theorem firstPortKeys90 : firstR90.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR90, List.all_append, Bool.true_and, firstPortKeys90Part0, firstPortKeys90Part1]
#print axioms firstPortKeys90

end Conjectures.Erdos.P931.FourThree
