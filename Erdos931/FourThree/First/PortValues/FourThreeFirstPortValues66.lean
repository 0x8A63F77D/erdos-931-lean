module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue66_0_0 : firstRowOk ((66,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : FirstRowKey) = firstBEntry110.1 from rfl, firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue66_0_0

theorem firstPortKey66_0_0 : decide (((66,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey66_0_0

theorem firstPortValue66_0_1 : firstRowOk ((66,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : FirstRowKey) = firstBEntry111.1 from rfl, firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue66_0_1

theorem firstPortKey66_0_1 : decide (((66,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey66_0_1

theorem firstPortValue66_0_2 : firstRowOk ((66,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue66_0_2

theorem firstPortKey66_0_2 : decide (((66,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey66_0_2

theorem firstPortValue66_0_3 : firstRowOk ((66,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue66_0_3

theorem firstPortKey66_0_3 : decide (((66,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey66_0_3

theorem firstPortValue66_0_4 : firstRowOk ((66,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue66_0_4

theorem firstPortKey66_0_4 : decide (((66,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey66_0_4

theorem firstPortValue66_0_5 : firstRowOk ((66,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue66_0_5

theorem firstPortKey66_0_5 : decide (((66,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey66_0_5

theorem firstPortValue66_0_6 : firstRowOk ((66,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue66_0_6

theorem firstPortKey66_0_6 : decide (((66,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey66_0_6

theorem firstPortValue66_0_7 : firstRowOk ((66,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue66_0_7

theorem firstPortKey66_0_7 : decide (((66,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey66_0_7

theorem firstPortValues66Part0 : firstR66Part0.all firstRowOk = true := by
  simp only [firstR66Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue66_0_0, firstPortValue66_0_1, firstPortValue66_0_2, firstPortValue66_0_3, firstPortValue66_0_4, firstPortValue66_0_5, firstPortValue66_0_6, firstPortValue66_0_7]
#print axioms firstPortValues66Part0

theorem firstPortKeys66Part0 : firstR66Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey66_0_0, firstPortKey66_0_1, firstPortKey66_0_2, firstPortKey66_0_3, firstPortKey66_0_4, firstPortKey66_0_5, firstPortKey66_0_6, firstPortKey66_0_7, True.intro⟩
#print axioms firstPortKeys66Part0

theorem firstPortValue66_1_0 : firstRowOk ((66,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue66_1_0

theorem firstPortKey66_1_0 : decide (((66,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey66_1_0

theorem firstPortValue66_1_1 : firstRowOk ((66,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue66_1_1

theorem firstPortKey66_1_1 : decide (((66,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey66_1_1

theorem firstPortValue66_1_2 : firstRowOk ((66,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue66_1_2

theorem firstPortKey66_1_2 : decide (((66,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey66_1_2

theorem firstPortValue66_1_3 : firstRowOk ((66,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue66_1_3

theorem firstPortKey66_1_3 : decide (((66,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey66_1_3

theorem firstPortValue66_1_4 : firstRowOk ((66,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue66_1_4

theorem firstPortKey66_1_4 : decide (((66,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey66_1_4

theorem firstPortValue66_1_5 : firstRowOk ((66,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue66_1_5

theorem firstPortKey66_1_5 : decide (((66,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey66_1_5

theorem firstPortValue66_1_6 : firstRowOk ((66,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue66_1_6

theorem firstPortKey66_1_6 : decide (((66,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey66_1_6

theorem firstPortValue66_1_7 : firstRowOk ((66,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue66_1_7

theorem firstPortKey66_1_7 : decide (((66,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey66_1_7

theorem firstPortValues66Part1 : firstR66Part1.all firstRowOk = true := by
  simp only [firstR66Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue66_1_0, firstPortValue66_1_1, firstPortValue66_1_2, firstPortValue66_1_3, firstPortValue66_1_4, firstPortValue66_1_5, firstPortValue66_1_6, firstPortValue66_1_7]
#print axioms firstPortValues66Part1

theorem firstPortKeys66Part1 : firstR66Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey66_1_0, firstPortKey66_1_1, firstPortKey66_1_2, firstPortKey66_1_3, firstPortKey66_1_4, firstPortKey66_1_5, firstPortKey66_1_6, firstPortKey66_1_7, True.intro⟩
#print axioms firstPortKeys66Part1

theorem firstPortValue66_2_0 : firstRowOk ((66,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue66_2_0

theorem firstPortKey66_2_0 : decide (((66,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey66_2_0

theorem firstPortValue66_2_1 : firstRowOk ((66,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : FirstRowKey) = firstBEntry171.1 from rfl, firstPortBLookup171]
  decide +kernel
#print axioms firstPortValue66_2_1

theorem firstPortKey66_2_1 : decide (((66,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey66_2_1

theorem firstPortValue66_2_2 : firstRowOk ((66,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue66_2_2

theorem firstPortKey66_2_2 : decide (((66,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey66_2_2

theorem firstPortValue66_2_3 : firstRowOk ((66,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : FirstRowKey) = firstBEntry172.1 from rfl, firstPortBLookup172]
  decide +kernel
#print axioms firstPortValue66_2_3

theorem firstPortKey66_2_3 : decide (((66,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey66_2_3

theorem firstPortValue66_2_4 : firstRowOk ((66,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : FirstRowKey) = firstBEntry167.1 from rfl, firstPortBLookup167]
  decide +kernel
#print axioms firstPortValue66_2_4

theorem firstPortKey66_2_4 : decide (((66,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey66_2_4

theorem firstPortValue66_2_5 : firstRowOk ((66,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,0⟩ : FirstRowKey) = firstBEntry173.1 from rfl, firstPortBLookup173]
  decide +kernel
#print axioms firstPortValue66_2_5

theorem firstPortKey66_2_5 : decide (((66,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey66_2_5

theorem firstPortValues66Part2 : firstR66Part2.all firstRowOk = true := by
  simp only [firstR66Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue66_2_0, firstPortValue66_2_1, firstPortValue66_2_2, firstPortValue66_2_3, firstPortValue66_2_4, firstPortValue66_2_5]
#print axioms firstPortValues66Part2

theorem firstPortKeys66Part2 : firstR66Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey66_2_0, firstPortKey66_2_1, firstPortKey66_2_2, firstPortKey66_2_3, firstPortKey66_2_4, firstPortKey66_2_5, True.intro⟩
#print axioms firstPortKeys66Part2

theorem firstPortValues66 : firstR66.all firstRowOk = true := by
  simp only [firstR66, List.all_append, Bool.true_and, firstPortValues66Part0, firstPortValues66Part1, firstPortValues66Part2]
#print axioms firstPortValues66

theorem firstPortKeys66 : firstR66.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66, List.all_append, Bool.true_and, firstPortKeys66Part0, firstPortKeys66Part1, firstPortKeys66Part2]
#print axioms firstPortKeys66

end Conjectures.Erdos.P931.FourThree
