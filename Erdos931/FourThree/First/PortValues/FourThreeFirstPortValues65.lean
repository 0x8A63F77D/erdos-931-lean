module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue65_0_0 : firstRowOk ((65,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : FirstRowKey) = firstBEntry110.1 from rfl, firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue65_0_0

theorem firstPortKey65_0_0 : decide (((65,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey65_0_0

theorem firstPortValue65_0_1 : firstRowOk ((65,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : FirstRowKey) = firstBEntry111.1 from rfl, firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue65_0_1

theorem firstPortKey65_0_1 : decide (((65,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey65_0_1

theorem firstPortValue65_0_2 : firstRowOk ((65,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : FirstRowKey) = firstBEntry112.1 from rfl, firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue65_0_2

theorem firstPortKey65_0_2 : decide (((65,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey65_0_2

theorem firstPortValue65_0_3 : firstRowOk ((65,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : FirstRowKey) = firstBEntry113.1 from rfl, firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue65_0_3

theorem firstPortKey65_0_3 : decide (((65,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey65_0_3

theorem firstPortValue65_0_4 : firstRowOk ((65,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : FirstRowKey) = firstBEntry118.1 from rfl, firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue65_0_4

theorem firstPortKey65_0_4 : decide (((65,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey65_0_4

theorem firstPortValue65_0_5 : firstRowOk ((65,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : FirstRowKey) = firstBEntry119.1 from rfl, firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue65_0_5

theorem firstPortKey65_0_5 : decide (((65,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey65_0_5

theorem firstPortValue65_0_6 : firstRowOk ((65,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : FirstRowKey) = firstBEntry134.1 from rfl, firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue65_0_6

theorem firstPortKey65_0_6 : decide (((65,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey65_0_6

theorem firstPortValue65_0_7 : firstRowOk ((65,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,0⟩ : FirstRowKey) = firstBEntry135.1 from rfl, firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue65_0_7

theorem firstPortKey65_0_7 : decide (((65,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey65_0_7

theorem firstPortValues65Part0 : firstR65Part0.all firstRowOk = true := by
  simp only [firstR65Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue65_0_0, firstPortValue65_0_1, firstPortValue65_0_2, firstPortValue65_0_3, firstPortValue65_0_4, firstPortValue65_0_5, firstPortValue65_0_6, firstPortValue65_0_7]
#print axioms firstPortValues65Part0

theorem firstPortKeys65Part0 : firstR65Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey65_0_0, firstPortKey65_0_1, firstPortKey65_0_2, firstPortKey65_0_3, firstPortKey65_0_4, firstPortKey65_0_5, firstPortKey65_0_6, firstPortKey65_0_7, True.intro⟩
#print axioms firstPortKeys65Part0

theorem firstPortValue65_1_0 : firstRowOk ((65,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue65_1_0

theorem firstPortKey65_1_0 : decide (((65,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey65_1_0

theorem firstPortValue65_1_1 : firstRowOk ((65,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue65_1_1

theorem firstPortKey65_1_1 : decide (((65,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey65_1_1

theorem firstPortValue65_1_2 : firstRowOk ((65,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue65_1_2

theorem firstPortKey65_1_2 : decide (((65,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey65_1_2

theorem firstPortValue65_1_3 : firstRowOk ((65,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue65_1_3

theorem firstPortKey65_1_3 : decide (((65,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey65_1_3

theorem firstPortValue65_1_4 : firstRowOk ((65,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue65_1_4

theorem firstPortKey65_1_4 : decide (((65,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey65_1_4

theorem firstPortValue65_1_5 : firstRowOk ((65,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue65_1_5

theorem firstPortKey65_1_5 : decide (((65,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey65_1_5

theorem firstPortValue65_1_6 : firstRowOk ((65,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue65_1_6

theorem firstPortKey65_1_6 : decide (((65,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey65_1_6

theorem firstPortValue65_1_7 : firstRowOk ((65,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue65_1_7

theorem firstPortKey65_1_7 : decide (((65,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey65_1_7

theorem firstPortValues65Part1 : firstR65Part1.all firstRowOk = true := by
  simp only [firstR65Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue65_1_0, firstPortValue65_1_1, firstPortValue65_1_2, firstPortValue65_1_3, firstPortValue65_1_4, firstPortValue65_1_5, firstPortValue65_1_6, firstPortValue65_1_7]
#print axioms firstPortValues65Part1

theorem firstPortKeys65Part1 : firstR65Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey65_1_0, firstPortKey65_1_1, firstPortKey65_1_2, firstPortKey65_1_3, firstPortKey65_1_4, firstPortKey65_1_5, firstPortKey65_1_6, firstPortKey65_1_7, True.intro⟩
#print axioms firstPortKeys65Part1

theorem firstPortValue65_2_0 : firstRowOk ((65,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue65_2_0

theorem firstPortKey65_2_0 : decide (((65,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey65_2_0

theorem firstPortValue65_2_1 : firstRowOk ((65,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue65_2_1

theorem firstPortKey65_2_1 : decide (((65,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey65_2_1

theorem firstPortValue65_2_2 : firstRowOk ((65,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue65_2_2

theorem firstPortKey65_2_2 : decide (((65,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey65_2_2

theorem firstPortValue65_2_3 : firstRowOk ((65,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue65_2_3

theorem firstPortKey65_2_3 : decide (((65,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey65_2_3

theorem firstPortValue65_2_4 : firstRowOk ((65,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue65_2_4

theorem firstPortKey65_2_4 : decide (((65,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey65_2_4

theorem firstPortValue65_2_5 : firstRowOk ((65,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : FirstRowKey) = firstBEntry167.1 from rfl, firstPortBLookup167]
  decide +kernel
#print axioms firstPortValue65_2_5

theorem firstPortKey65_2_5 : decide (((65,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey65_2_5

theorem firstPortValues65Part2 : firstR65Part2.all firstRowOk = true := by
  simp only [firstR65Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue65_2_0, firstPortValue65_2_1, firstPortValue65_2_2, firstPortValue65_2_3, firstPortValue65_2_4, firstPortValue65_2_5]
#print axioms firstPortValues65Part2

theorem firstPortKeys65Part2 : firstR65Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey65_2_0, firstPortKey65_2_1, firstPortKey65_2_2, firstPortKey65_2_3, firstPortKey65_2_4, firstPortKey65_2_5, True.intro⟩
#print axioms firstPortKeys65Part2

theorem firstPortValues65 : firstR65.all firstRowOk = true := by
  simp only [firstR65, List.all_append, Bool.true_and, firstPortValues65Part0, firstPortValues65Part1, firstPortValues65Part2]
#print axioms firstPortValues65

theorem firstPortKeys65 : firstR65.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65, List.all_append, Bool.true_and, firstPortKeys65Part0, firstPortKeys65Part1, firstPortKeys65Part2]
#print axioms firstPortKeys65

end Conjectures.Erdos.P931.FourThree
