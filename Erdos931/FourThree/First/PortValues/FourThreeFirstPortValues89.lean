module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue89_0_0 : firstRowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue89_0_0

theorem firstPortKey89_0_0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey89_0_0

theorem firstPortValue89_0_1 : firstRowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue89_0_1

theorem firstPortKey89_0_1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey89_0_1

theorem firstPortValue89_0_2 : firstRowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue89_0_2

theorem firstPortKey89_0_2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey89_0_2

theorem firstPortValue89_0_3 : firstRowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue89_0_3

theorem firstPortKey89_0_3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey89_0_3

theorem firstPortValue89_0_4 : firstRowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue89_0_4

theorem firstPortKey89_0_4 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey89_0_4

theorem firstPortValue89_0_5 : firstRowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue89_0_5

theorem firstPortKey89_0_5 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey89_0_5

theorem firstPortValue89_0_6 : firstRowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue89_0_6

theorem firstPortKey89_0_6 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey89_0_6

theorem firstPortValue89_0_7 : firstRowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue89_0_7

theorem firstPortKey89_0_7 : decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey89_0_7

theorem firstPortValues89Part0 : firstR89Part0.all firstRowOk = true := by
  simp only [firstR89Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue89_0_0, firstPortValue89_0_1, firstPortValue89_0_2, firstPortValue89_0_3, firstPortValue89_0_4, firstPortValue89_0_5, firstPortValue89_0_6, firstPortValue89_0_7]
#print axioms firstPortValues89Part0

theorem firstPortKeys89Part0 : firstR89Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR89Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey89_0_0, firstPortKey89_0_1, firstPortKey89_0_2, firstPortKey89_0_3, firstPortKey89_0_4, firstPortKey89_0_5, firstPortKey89_0_6, firstPortKey89_0_7, True.intro⟩
#print axioms firstPortKeys89Part0

theorem firstPortValue89_1_0 : firstRowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue89_1_0

theorem firstPortKey89_1_0 : decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey89_1_0

theorem firstPortValues89Part1 : firstR89Part1.all firstRowOk = true := by
  simp only [firstR89Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue89_1_0]
#print axioms firstPortValues89Part1

theorem firstPortKeys89Part1 : firstR89Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR89Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey89_1_0, True.intro⟩
#print axioms firstPortKeys89Part1

theorem firstPortValues89 : firstR89.all firstRowOk = true := by
  simp only [firstR89, List.all_append, Bool.true_and, firstPortValues89Part0, firstPortValues89Part1]
#print axioms firstPortValues89

theorem firstPortKeys89 : firstR89.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR89, List.all_append, Bool.true_and, firstPortKeys89Part0, firstPortKeys89Part1]
#print axioms firstPortKeys89

end Conjectures.Erdos.P931.FourThree
