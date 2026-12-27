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

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue67_0_0 : firstRowOk ((67,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue67_0_0

theorem firstPortKey67_0_0 : decide (((67,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey67_0_0

theorem firstPortValue67_0_1 : firstRowOk ((67,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue67_0_1

theorem firstPortKey67_0_1 : decide (((67,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey67_0_1

theorem firstPortValue67_0_2 : firstRowOk ((67,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue67_0_2

theorem firstPortKey67_0_2 : decide (((67,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey67_0_2

theorem firstPortValue67_0_3 : firstRowOk ((67,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue67_0_3

theorem firstPortKey67_0_3 : decide (((67,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey67_0_3

theorem firstPortValue67_0_4 : firstRowOk ((67,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue67_0_4

theorem firstPortKey67_0_4 : decide (((67,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey67_0_4

theorem firstPortValue67_0_5 : firstRowOk ((67,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue67_0_5

theorem firstPortKey67_0_5 : decide (((67,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey67_0_5

theorem firstPortValue67_0_6 : firstRowOk ((67,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : FirstRowKey) = firstBEntry174.1 from rfl, firstPortBLookup174]
  decide +kernel
#print axioms firstPortValue67_0_6

theorem firstPortKey67_0_6 : decide (((67,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey67_0_6

theorem firstPortValue67_0_7 : firstRowOk ((67,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue67_0_7

theorem firstPortKey67_0_7 : decide (((67,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey67_0_7

theorem firstPortValues67Part0 : firstR67Part0.all firstRowOk = true := by
  simp only [firstR67Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_0_0, firstPortValue67_0_1, firstPortValue67_0_2, firstPortValue67_0_3, firstPortValue67_0_4, firstPortValue67_0_5, firstPortValue67_0_6, firstPortValue67_0_7]
#print axioms firstPortValues67Part0

theorem firstPortKeys67Part0 : firstR67Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_0_0, firstPortKey67_0_1, firstPortKey67_0_2, firstPortKey67_0_3, firstPortKey67_0_4, firstPortKey67_0_5, firstPortKey67_0_6, firstPortKey67_0_7, True.intro⟩
#print axioms firstPortKeys67Part0

theorem firstPortValue67_1_0 : firstRowOk ((67,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue67_1_0

theorem firstPortKey67_1_0 : decide (((67,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey67_1_0

theorem firstPortValue67_1_1 : firstRowOk ((67,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue67_1_1

theorem firstPortKey67_1_1 : decide (((67,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey67_1_1

theorem firstPortValue67_1_2 : firstRowOk ((67,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue67_1_2

theorem firstPortKey67_1_2 : decide (((67,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey67_1_2

theorem firstPortValue67_1_3 : firstRowOk ((67,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : FirstRowKey) = firstBEntry175.1 from rfl, firstPortBLookup175]
  decide +kernel
#print axioms firstPortValue67_1_3

theorem firstPortKey67_1_3 : decide (((67,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey67_1_3

theorem firstPortValue67_1_4 : firstRowOk ((67,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue67_1_4

theorem firstPortKey67_1_4 : decide (((67,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey67_1_4

theorem firstPortValue67_1_5 : firstRowOk ((67,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue67_1_5

theorem firstPortKey67_1_5 : decide (((67,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey67_1_5

theorem firstPortValue67_1_6 : firstRowOk ((67,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : FirstRowKey) = firstBEntry176.1 from rfl, firstPortBLookup176]
  decide +kernel
#print axioms firstPortValue67_1_6

theorem firstPortKey67_1_6 : decide (((67,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey67_1_6

theorem firstPortValue67_1_7 : firstRowOk ((67,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : FirstRowKey) = firstBEntry177.1 from rfl, firstPortBLookup177]
  decide +kernel
#print axioms firstPortValue67_1_7

theorem firstPortKey67_1_7 : decide (((67,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey67_1_7

theorem firstPortValues67Part1 : firstR67Part1.all firstRowOk = true := by
  simp only [firstR67Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_1_0, firstPortValue67_1_1, firstPortValue67_1_2, firstPortValue67_1_3, firstPortValue67_1_4, firstPortValue67_1_5, firstPortValue67_1_6, firstPortValue67_1_7]
#print axioms firstPortValues67Part1

theorem firstPortKeys67Part1 : firstR67Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_1_0, firstPortKey67_1_1, firstPortKey67_1_2, firstPortKey67_1_3, firstPortKey67_1_4, firstPortKey67_1_5, firstPortKey67_1_6, firstPortKey67_1_7, True.intro⟩
#print axioms firstPortKeys67Part1

theorem firstPortValue67_2_0 : firstRowOk ((67,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue67_2_0

theorem firstPortKey67_2_0 : decide (((67,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey67_2_0

theorem firstPortValue67_2_1 : firstRowOk ((67,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue67_2_1

theorem firstPortKey67_2_1 : decide (((67,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey67_2_1

theorem firstPortValue67_2_2 : firstRowOk ((67,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue67_2_2

theorem firstPortKey67_2_2 : decide (((67,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey67_2_2

theorem firstPortValue67_2_3 : firstRowOk ((67,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue67_2_3

theorem firstPortKey67_2_3 : decide (((67,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey67_2_3

theorem firstPortValue67_2_4 : firstRowOk ((67,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : FirstRowKey) = firstBEntry171.1 from rfl, firstPortBLookup171]
  decide +kernel
#print axioms firstPortValue67_2_4

theorem firstPortKey67_2_4 : decide (((67,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey67_2_4

theorem firstPortValue67_2_5 : firstRowOk ((67,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,0⟩ : FirstRowKey) = firstBEntry179.1 from rfl, firstPortBLookup179]
  decide +kernel
#print axioms firstPortValue67_2_5

theorem firstPortKey67_2_5 : decide (((67,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey67_2_5

theorem firstPortValue67_2_6 : firstRowOk ((67,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue67_2_6

theorem firstPortKey67_2_6 : decide (((67,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey67_2_6

theorem firstPortValue67_2_7 : firstRowOk ((67,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : FirstRowKey) = firstBEntry172.1 from rfl, firstPortBLookup172]
  decide +kernel
#print axioms firstPortValue67_2_7

theorem firstPortKey67_2_7 : decide (((67,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey67_2_7

theorem firstPortValues67Part2 : firstR67Part2.all firstRowOk = true := by
  simp only [firstR67Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_2_0, firstPortValue67_2_1, firstPortValue67_2_2, firstPortValue67_2_3, firstPortValue67_2_4, firstPortValue67_2_5, firstPortValue67_2_6, firstPortValue67_2_7]
#print axioms firstPortValues67Part2

theorem firstPortKeys67Part2 : firstR67Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_2_0, firstPortKey67_2_1, firstPortKey67_2_2, firstPortKey67_2_3, firstPortKey67_2_4, firstPortKey67_2_5, firstPortKey67_2_6, firstPortKey67_2_7, True.intro⟩
#print axioms firstPortKeys67Part2

theorem firstPortValue67_3_0 : firstRowOk ((67,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,1⟩ : FirstRowKey) = firstBEntry180.1 from rfl, firstPortBLookup180]
  decide +kernel
#print axioms firstPortValue67_3_0

theorem firstPortKey67_3_0 : decide (((67,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey67_3_0

theorem firstPortValue67_3_1 : firstRowOk ((67,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,2⟩ : FirstRowKey) = firstBEntry181.1 from rfl, firstPortBLookup181]
  decide +kernel
#print axioms firstPortValue67_3_1

theorem firstPortKey67_3_1 : decide (((67,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey67_3_1

theorem firstPortValue67_3_2 : firstRowOk ((67,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : FirstRowKey) = firstBEntry167.1 from rfl, firstPortBLookup167]
  decide +kernel
#print axioms firstPortValue67_3_2

theorem firstPortKey67_3_2 : decide (((67,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey67_3_2

theorem firstPortValue67_3_3 : firstRowOk ((67,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,0⟩ : FirstRowKey) = firstBEntry173.1 from rfl, firstPortBLookup173]
  decide +kernel
#print axioms firstPortValue67_3_3

theorem firstPortKey67_3_3 : decide (((67,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey67_3_3

theorem firstPortValue67_3_4 : firstRowOk ((67,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,2,0⟩ : FirstRowKey) = firstBEntry182.1 from rfl, firstPortBLookup182]
  decide +kernel
#print axioms firstPortValue67_3_4

theorem firstPortKey67_3_4 : decide (((67,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem182)
#print axioms firstPortKey67_3_4

theorem firstPortValue67_3_5 : firstRowOk ((67,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,1⟩ : FirstRowKey) = firstBEntry183.1 from rfl, firstPortBLookup183]
  decide +kernel
#print axioms firstPortValue67_3_5

theorem firstPortKey67_3_5 : decide (((67,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem183)
#print axioms firstPortKey67_3_5

theorem firstPortValue67_3_6 : firstRowOk ((67,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,4,1,0,0⟩ : FirstRowKey) = firstBEntry184.1 from rfl, firstPortBLookup184]
  decide +kernel
#print axioms firstPortValue67_3_6

theorem firstPortKey67_3_6 : decide (((67,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem184)
#print axioms firstPortKey67_3_6

theorem firstPortValues67Part3 : firstR67Part3.all firstRowOk = true := by
  simp only [firstR67Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_3_0, firstPortValue67_3_1, firstPortValue67_3_2, firstPortValue67_3_3, firstPortValue67_3_4, firstPortValue67_3_5, firstPortValue67_3_6]
#print axioms firstPortValues67Part3

theorem firstPortKeys67Part3 : firstR67Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_3_0, firstPortKey67_3_1, firstPortKey67_3_2, firstPortKey67_3_3, firstPortKey67_3_4, firstPortKey67_3_5, firstPortKey67_3_6, True.intro⟩
#print axioms firstPortKeys67Part3

theorem firstPortValues67 : firstR67.all firstRowOk = true := by
  simp only [firstR67, List.all_append, Bool.true_and, firstPortValues67Part0, firstPortValues67Part1, firstPortValues67Part2, firstPortValues67Part3]
#print axioms firstPortValues67

theorem firstPortKeys67 : firstR67.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67, List.all_append, Bool.true_and, firstPortKeys67Part0, firstPortKeys67Part1, firstPortKeys67Part2, firstPortKeys67Part3]
#print axioms firstPortKeys67

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue68_0_0 : firstRowOk ((68,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue68_0_0

theorem firstPortKey68_0_0 : decide (((68,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey68_0_0

theorem firstPortValue68_0_1 : firstRowOk ((68,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue68_0_1

theorem firstPortKey68_0_1 : decide (((68,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey68_0_1

theorem firstPortValue68_0_2 : firstRowOk ((68,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue68_0_2

theorem firstPortKey68_0_2 : decide (((68,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey68_0_2

theorem firstPortValue68_0_3 : firstRowOk ((68,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue68_0_3

theorem firstPortKey68_0_3 : decide (((68,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey68_0_3

theorem firstPortValue68_0_4 : firstRowOk ((68,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue68_0_4

theorem firstPortKey68_0_4 : decide (((68,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey68_0_4

theorem firstPortValue68_0_5 : firstRowOk ((68,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue68_0_5

theorem firstPortKey68_0_5 : decide (((68,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey68_0_5

theorem firstPortValue68_0_6 : firstRowOk ((68,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : FirstRowKey) = firstBEntry174.1 from rfl, firstPortBLookup174]
  decide +kernel
#print axioms firstPortValue68_0_6

theorem firstPortKey68_0_6 : decide (((68,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey68_0_6

theorem firstPortValue68_0_7 : firstRowOk ((68,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : FirstRowKey) = firstBEntry185.1 from rfl, firstPortBLookup185]
  decide +kernel
#print axioms firstPortValue68_0_7

theorem firstPortKey68_0_7 : decide (((68,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem185)
#print axioms firstPortKey68_0_7

theorem firstPortValues68Part0 : firstR68Part0.all firstRowOk = true := by
  simp only [firstR68Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_0_0, firstPortValue68_0_1, firstPortValue68_0_2, firstPortValue68_0_3, firstPortValue68_0_4, firstPortValue68_0_5, firstPortValue68_0_6, firstPortValue68_0_7]
#print axioms firstPortValues68Part0

theorem firstPortKeys68Part0 : firstR68Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_0_0, firstPortKey68_0_1, firstPortKey68_0_2, firstPortKey68_0_3, firstPortKey68_0_4, firstPortKey68_0_5, firstPortKey68_0_6, firstPortKey68_0_7, True.intro⟩
#print axioms firstPortKeys68Part0

theorem firstPortValue68_1_0 : firstRowOk ((68,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue68_1_0

theorem firstPortKey68_1_0 : decide (((68,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey68_1_0

theorem firstPortValue68_1_1 : firstRowOk ((68,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue68_1_1

theorem firstPortKey68_1_1 : decide (((68,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey68_1_1

theorem firstPortValue68_1_2 : firstRowOk ((68,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue68_1_2

theorem firstPortKey68_1_2 : decide (((68,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey68_1_2

theorem firstPortValue68_1_3 : firstRowOk ((68,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue68_1_3

theorem firstPortKey68_1_3 : decide (((68,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey68_1_3

theorem firstPortValue68_1_4 : firstRowOk ((68,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : FirstRowKey) = firstBEntry175.1 from rfl, firstPortBLookup175]
  decide +kernel
#print axioms firstPortValue68_1_4

theorem firstPortKey68_1_4 : decide (((68,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey68_1_4

theorem firstPortValue68_1_5 : firstRowOk ((68,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : FirstRowKey) = firstBEntry186.1 from rfl, firstPortBLookup186]
  decide +kernel
#print axioms firstPortValue68_1_5

theorem firstPortKey68_1_5 : decide (((68,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem186)
#print axioms firstPortKey68_1_5

theorem firstPortValue68_1_6 : firstRowOk ((68,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue68_1_6

theorem firstPortKey68_1_6 : decide (((68,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey68_1_6

theorem firstPortValue68_1_7 : firstRowOk ((68,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue68_1_7

theorem firstPortKey68_1_7 : decide (((68,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey68_1_7

theorem firstPortValues68Part1 : firstR68Part1.all firstRowOk = true := by
  simp only [firstR68Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_1_0, firstPortValue68_1_1, firstPortValue68_1_2, firstPortValue68_1_3, firstPortValue68_1_4, firstPortValue68_1_5, firstPortValue68_1_6, firstPortValue68_1_7]
#print axioms firstPortValues68Part1

theorem firstPortKeys68Part1 : firstR68Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_1_0, firstPortKey68_1_1, firstPortKey68_1_2, firstPortKey68_1_3, firstPortKey68_1_4, firstPortKey68_1_5, firstPortKey68_1_6, firstPortKey68_1_7, True.intro⟩
#print axioms firstPortKeys68Part1

theorem firstPortValue68_2_0 : firstRowOk ((68,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : FirstRowKey) = firstBEntry176.1 from rfl, firstPortBLookup176]
  decide +kernel
#print axioms firstPortValue68_2_0

theorem firstPortKey68_2_0 : decide (((68,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey68_2_0

theorem firstPortValue68_2_1 : firstRowOk ((68,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : FirstRowKey) = firstBEntry187.1 from rfl, firstPortBLookup187]
  decide +kernel
#print axioms firstPortValue68_2_1

theorem firstPortKey68_2_1 : decide (((68,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem187)
#print axioms firstPortKey68_2_1

theorem firstPortValue68_2_2 : firstRowOk ((68,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : FirstRowKey) = firstBEntry177.1 from rfl, firstPortBLookup177]
  decide +kernel
#print axioms firstPortValue68_2_2

theorem firstPortKey68_2_2 : decide (((68,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey68_2_2

theorem firstPortValue68_2_3 : firstRowOk ((68,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : FirstRowKey) = firstBEntry188.1 from rfl, firstPortBLookup188]
  decide +kernel
#print axioms firstPortValue68_2_3

theorem firstPortKey68_2_3 : decide (((68,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem188)
#print axioms firstPortKey68_2_3

theorem firstPortValue68_2_4 : firstRowOk ((68,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue68_2_4

theorem firstPortKey68_2_4 : decide (((68,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey68_2_4

theorem firstPortValue68_2_5 : firstRowOk ((68,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : FirstRowKey) = firstBEntry189.1 from rfl, firstPortBLookup189]
  decide +kernel
#print axioms firstPortValue68_2_5

theorem firstPortKey68_2_5 : decide (((68,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey68_2_5

theorem firstPortValue68_2_6 : firstRowOk ((68,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : FirstRowKey) = firstBEntry190.1 from rfl, firstPortBLookup190]
  decide +kernel
#print axioms firstPortValue68_2_6

theorem firstPortKey68_2_6 : decide (((68,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey68_2_6

theorem firstPortValue68_2_7 : firstRowOk ((68,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : FirstRowKey) = firstBEntry191.1 from rfl, firstPortBLookup191]
  decide +kernel
#print axioms firstPortValue68_2_7

theorem firstPortKey68_2_7 : decide (((68,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey68_2_7

theorem firstPortValues68Part2 : firstR68Part2.all firstRowOk = true := by
  simp only [firstR68Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_2_0, firstPortValue68_2_1, firstPortValue68_2_2, firstPortValue68_2_3, firstPortValue68_2_4, firstPortValue68_2_5, firstPortValue68_2_6, firstPortValue68_2_7]
#print axioms firstPortValues68Part2

theorem firstPortKeys68Part2 : firstR68Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_2_0, firstPortKey68_2_1, firstPortKey68_2_2, firstPortKey68_2_3, firstPortKey68_2_4, firstPortKey68_2_5, firstPortKey68_2_6, firstPortKey68_2_7, True.intro⟩
#print axioms firstPortKeys68Part2

theorem firstPortValue68_3_0 : firstRowOk ((68,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue68_3_0

theorem firstPortKey68_3_0 : decide (((68,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey68_3_0

theorem firstPortValue68_3_1 : firstRowOk ((68,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue68_3_1

theorem firstPortKey68_3_1 : decide (((68,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey68_3_1

theorem firstPortValue68_3_2 : firstRowOk ((68,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue68_3_2

theorem firstPortKey68_3_2 : decide (((68,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey68_3_2

theorem firstPortValue68_3_3 : firstRowOk ((68,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : FirstRowKey) = firstBEntry171.1 from rfl, firstPortBLookup171]
  decide +kernel
#print axioms firstPortValue68_3_3

theorem firstPortKey68_3_3 : decide (((68,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey68_3_3

theorem firstPortValue68_3_4 : firstRowOk ((68,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,0⟩ : FirstRowKey) = firstBEntry179.1 from rfl, firstPortBLookup179]
  decide +kernel
#print axioms firstPortValue68_3_4

theorem firstPortKey68_3_4 : decide (((68,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey68_3_4

theorem firstPortValue68_3_5 : firstRowOk ((68,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,5,0⟩ : FirstRowKey) = firstBEntry192.1 from rfl, firstPortBLookup192]
  decide +kernel
#print axioms firstPortValue68_3_5

theorem firstPortKey68_3_5 : decide (((68,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem192)
#print axioms firstPortKey68_3_5

theorem firstPortValue68_3_6 : firstRowOk ((68,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue68_3_6

theorem firstPortKey68_3_6 : decide (((68,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey68_3_6

theorem firstPortValue68_3_7 : firstRowOk ((68,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : FirstRowKey) = firstBEntry172.1 from rfl, firstPortBLookup172]
  decide +kernel
#print axioms firstPortValue68_3_7

theorem firstPortKey68_3_7 : decide (((68,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey68_3_7

theorem firstPortValues68Part3 : firstR68Part3.all firstRowOk = true := by
  simp only [firstR68Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_3_0, firstPortValue68_3_1, firstPortValue68_3_2, firstPortValue68_3_3, firstPortValue68_3_4, firstPortValue68_3_5, firstPortValue68_3_6, firstPortValue68_3_7]
#print axioms firstPortValues68Part3

theorem firstPortKeys68Part3 : firstR68Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_3_0, firstPortKey68_3_1, firstPortKey68_3_2, firstPortKey68_3_3, firstPortKey68_3_4, firstPortKey68_3_5, firstPortKey68_3_6, firstPortKey68_3_7, True.intro⟩
#print axioms firstPortKeys68Part3

theorem firstPortValue68_4_0 : firstRowOk ((68,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,1⟩ : FirstRowKey) = firstBEntry180.1 from rfl, firstPortBLookup180]
  decide +kernel
#print axioms firstPortValue68_4_0

theorem firstPortKey68_4_0 : decide (((68,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey68_4_0

theorem firstPortValue68_4_1 : firstRowOk ((68,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,1⟩ : FirstRowKey) = firstBEntry193.1 from rfl, firstPortBLookup193]
  decide +kernel
#print axioms firstPortValue68_4_1

theorem firstPortKey68_4_1 : decide (((68,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem193)
#print axioms firstPortKey68_4_1

theorem firstPortValue68_4_2 : firstRowOk ((68,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,2⟩ : FirstRowKey) = firstBEntry181.1 from rfl, firstPortBLookup181]
  decide +kernel
#print axioms firstPortValue68_4_2

theorem firstPortKey68_4_2 : decide (((68,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey68_4_2

theorem firstPortValue68_4_3 : firstRowOk ((68,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,2⟩ : FirstRowKey) = firstBEntry194.1 from rfl, firstPortBLookup194]
  decide +kernel
#print axioms firstPortValue68_4_3

theorem firstPortKey68_4_3 : decide (((68,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem194)
#print axioms firstPortKey68_4_3

theorem firstPortValue68_4_4 : firstRowOk ((68,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : FirstRowKey) = firstBEntry167.1 from rfl, firstPortBLookup167]
  decide +kernel
#print axioms firstPortValue68_4_4

theorem firstPortKey68_4_4 : decide (((68,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey68_4_4

theorem firstPortValue68_4_5 : firstRowOk ((68,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,0⟩ : FirstRowKey) = firstBEntry173.1 from rfl, firstPortBLookup173]
  decide +kernel
#print axioms firstPortValue68_4_5

theorem firstPortKey68_4_5 : decide (((68,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey68_4_5

theorem firstPortValue68_4_6 : firstRowOk ((68,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,2,0⟩ : FirstRowKey) = firstBEntry182.1 from rfl, firstPortBLookup182]
  decide +kernel
#print axioms firstPortValue68_4_6

theorem firstPortKey68_4_6 : decide (((68,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem182)
#print axioms firstPortKey68_4_6

theorem firstPortValue68_4_7 : firstRowOk ((68,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,3,0⟩ : FirstRowKey) = firstBEntry195.1 from rfl, firstPortBLookup195]
  decide +kernel
#print axioms firstPortValue68_4_7

theorem firstPortKey68_4_7 : decide (((68,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem195)
#print axioms firstPortKey68_4_7

theorem firstPortValues68Part4 : firstR68Part4.all firstRowOk = true := by
  simp only [firstR68Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_4_0, firstPortValue68_4_1, firstPortValue68_4_2, firstPortValue68_4_3, firstPortValue68_4_4, firstPortValue68_4_5, firstPortValue68_4_6, firstPortValue68_4_7]
#print axioms firstPortValues68Part4

theorem firstPortKeys68Part4 : firstR68Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_4_0, firstPortKey68_4_1, firstPortKey68_4_2, firstPortKey68_4_3, firstPortKey68_4_4, firstPortKey68_4_5, firstPortKey68_4_6, firstPortKey68_4_7, True.intro⟩
#print axioms firstPortKeys68Part4

theorem firstPortValue68_5_0 : firstRowOk ((68,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,1⟩ : FirstRowKey) = firstBEntry183.1 from rfl, firstPortBLookup183]
  decide +kernel
#print axioms firstPortValue68_5_0

theorem firstPortKey68_5_0 : decide (((68,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem183)
#print axioms firstPortKey68_5_0

theorem firstPortValue68_5_1 : firstRowOk ((68,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,1⟩ : FirstRowKey) = firstBEntry196.1 from rfl, firstPortBLookup196]
  decide +kernel
#print axioms firstPortValue68_5_1

theorem firstPortKey68_5_1 : decide (((68,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem196)
#print axioms firstPortKey68_5_1

theorem firstPortValue68_5_2 : firstRowOk ((68,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,4,1,0,0⟩ : FirstRowKey) = firstBEntry184.1 from rfl, firstPortBLookup184]
  decide +kernel
#print axioms firstPortValue68_5_2

theorem firstPortKey68_5_2 : decide (((68,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem184)
#print axioms firstPortKey68_5_2

theorem firstPortValue68_5_3 : firstRowOk ((68,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,4,1,1,0⟩ : FirstRowKey) = firstBEntry197.1 from rfl, firstPortBLookup197]
  decide +kernel
#print axioms firstPortValue68_5_3

theorem firstPortKey68_5_3 : decide (((68,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem197)
#print axioms firstPortKey68_5_3

theorem firstPortValues68Part5 : firstR68Part5.all firstRowOk = true := by
  simp only [firstR68Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_5_0, firstPortValue68_5_1, firstPortValue68_5_2, firstPortValue68_5_3]
#print axioms firstPortValues68Part5

theorem firstPortKeys68Part5 : firstR68Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_5_0, firstPortKey68_5_1, firstPortKey68_5_2, firstPortKey68_5_3, True.intro⟩
#print axioms firstPortKeys68Part5

theorem firstPortValues68 : firstR68.all firstRowOk = true := by
  simp only [firstR68, List.all_append, Bool.true_and, firstPortValues68Part0, firstPortValues68Part1, firstPortValues68Part2, firstPortValues68Part3, firstPortValues68Part4, firstPortValues68Part5]
#print axioms firstPortValues68

theorem firstPortKeys68 : firstR68.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68, List.all_append, Bool.true_and, firstPortKeys68Part0, firstPortKeys68Part1, firstPortKeys68Part2, firstPortKeys68Part3, firstPortKeys68Part4, firstPortKeys68Part5]
#print axioms firstPortKeys68

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue69_0_0 : firstRowOk ((69,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue69_0_0

theorem firstPortKey69_0_0 : decide (((69,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey69_0_0

theorem firstPortValue69_0_1 : firstRowOk ((69,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue69_0_1

theorem firstPortKey69_0_1 : decide (((69,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey69_0_1

theorem firstPortValue69_0_2 : firstRowOk ((69,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue69_0_2

theorem firstPortKey69_0_2 : decide (((69,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey69_0_2

theorem firstPortValue69_0_3 : firstRowOk ((69,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue69_0_3

theorem firstPortKey69_0_3 : decide (((69,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey69_0_3

theorem firstPortValue69_0_4 : firstRowOk ((69,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue69_0_4

theorem firstPortKey69_0_4 : decide (((69,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey69_0_4

theorem firstPortValue69_0_5 : firstRowOk ((69,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue69_0_5

theorem firstPortKey69_0_5 : decide (((69,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey69_0_5

theorem firstPortValue69_0_6 : firstRowOk ((69,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : FirstRowKey) = firstBEntry174.1 from rfl, firstPortBLookup174]
  decide +kernel
#print axioms firstPortValue69_0_6

theorem firstPortKey69_0_6 : decide (((69,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey69_0_6

theorem firstPortValue69_0_7 : firstRowOk ((69,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : FirstRowKey) = firstBEntry185.1 from rfl, firstPortBLookup185]
  decide +kernel
#print axioms firstPortValue69_0_7

theorem firstPortKey69_0_7 : decide (((69,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem185)
#print axioms firstPortKey69_0_7

theorem firstPortValues69Part0 : firstR69Part0.all firstRowOk = true := by
  simp only [firstR69Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_0_0, firstPortValue69_0_1, firstPortValue69_0_2, firstPortValue69_0_3, firstPortValue69_0_4, firstPortValue69_0_5, firstPortValue69_0_6, firstPortValue69_0_7]
#print axioms firstPortValues69Part0

theorem firstPortKeys69Part0 : firstR69Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_0_0, firstPortKey69_0_1, firstPortKey69_0_2, firstPortKey69_0_3, firstPortKey69_0_4, firstPortKey69_0_5, firstPortKey69_0_6, firstPortKey69_0_7, True.intro⟩
#print axioms firstPortKeys69Part0

theorem firstPortValue69_1_0 : firstRowOk ((69,⟨3,1,1,1,8,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,8,0⟩ : FirstRowKey) = firstBEntry198.1 from rfl, firstPortBLookup198]
  decide +kernel
#print axioms firstPortValue69_1_0

theorem firstPortKey69_1_0 : decide (((69,⟨3,1,1,1,8,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem198)
#print axioms firstPortKey69_1_0

theorem firstPortValue69_1_1 : firstRowOk ((69,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue69_1_1

theorem firstPortKey69_1_1 : decide (((69,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey69_1_1

theorem firstPortValue69_1_2 : firstRowOk ((69,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue69_1_2

theorem firstPortKey69_1_2 : decide (((69,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey69_1_2

theorem firstPortValue69_1_3 : firstRowOk ((69,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue69_1_3

theorem firstPortKey69_1_3 : decide (((69,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey69_1_3

theorem firstPortValue69_1_4 : firstRowOk ((69,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue69_1_4

theorem firstPortKey69_1_4 : decide (((69,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey69_1_4

theorem firstPortValue69_1_5 : firstRowOk ((69,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : FirstRowKey) = firstBEntry175.1 from rfl, firstPortBLookup175]
  decide +kernel
#print axioms firstPortValue69_1_5

theorem firstPortKey69_1_5 : decide (((69,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey69_1_5

theorem firstPortValue69_1_6 : firstRowOk ((69,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : FirstRowKey) = firstBEntry186.1 from rfl, firstPortBLookup186]
  decide +kernel
#print axioms firstPortValue69_1_6

theorem firstPortKey69_1_6 : decide (((69,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem186)
#print axioms firstPortKey69_1_6

theorem firstPortValue69_1_7 : firstRowOk ((69,⟨3,1,1,1,6,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,1⟩ : FirstRowKey) = firstBEntry199.1 from rfl, firstPortBLookup199]
  decide +kernel
#print axioms firstPortValue69_1_7

theorem firstPortKey69_1_7 : decide (((69,⟨3,1,1,1,6,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem199)
#print axioms firstPortKey69_1_7

theorem firstPortValues69Part1 : firstR69Part1.all firstRowOk = true := by
  simp only [firstR69Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_1_0, firstPortValue69_1_1, firstPortValue69_1_2, firstPortValue69_1_3, firstPortValue69_1_4, firstPortValue69_1_5, firstPortValue69_1_6, firstPortValue69_1_7]
#print axioms firstPortValues69Part1

theorem firstPortKeys69Part1 : firstR69Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_1_0, firstPortKey69_1_1, firstPortKey69_1_2, firstPortKey69_1_3, firstPortKey69_1_4, firstPortKey69_1_5, firstPortKey69_1_6, firstPortKey69_1_7, True.intro⟩
#print axioms firstPortKeys69Part1

theorem firstPortValue69_2_0 : firstRowOk ((69,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue69_2_0

theorem firstPortKey69_2_0 : decide (((69,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey69_2_0

theorem firstPortValue69_2_1 : firstRowOk ((69,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue69_2_1

theorem firstPortKey69_2_1 : decide (((69,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey69_2_1

theorem firstPortValue69_2_2 : firstRowOk ((69,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : FirstRowKey) = firstBEntry176.1 from rfl, firstPortBLookup176]
  decide +kernel
#print axioms firstPortValue69_2_2

theorem firstPortKey69_2_2 : decide (((69,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey69_2_2

theorem firstPortValue69_2_3 : firstRowOk ((69,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : FirstRowKey) = firstBEntry187.1 from rfl, firstPortBLookup187]
  decide +kernel
#print axioms firstPortValue69_2_3

theorem firstPortKey69_2_3 : decide (((69,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem187)
#print axioms firstPortKey69_2_3

theorem firstPortValue69_2_4 : firstRowOk ((69,⟨3,1,1,1,4,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,2⟩ : FirstRowKey) = firstBEntry200.1 from rfl, firstPortBLookup200]
  decide +kernel
#print axioms firstPortValue69_2_4

theorem firstPortKey69_2_4 : decide (((69,⟨3,1,1,1,4,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem200)
#print axioms firstPortKey69_2_4

theorem firstPortValue69_2_5 : firstRowOk ((69,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : FirstRowKey) = firstBEntry177.1 from rfl, firstPortBLookup177]
  decide +kernel
#print axioms firstPortValue69_2_5

theorem firstPortKey69_2_5 : decide (((69,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey69_2_5

theorem firstPortValue69_2_6 : firstRowOk ((69,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : FirstRowKey) = firstBEntry188.1 from rfl, firstPortBLookup188]
  decide +kernel
#print axioms firstPortValue69_2_6

theorem firstPortKey69_2_6 : decide (((69,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem188)
#print axioms firstPortKey69_2_6

theorem firstPortValue69_2_7 : firstRowOk ((69,⟨3,1,1,1,2,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,3⟩ : FirstRowKey) = firstBEntry201.1 from rfl, firstPortBLookup201]
  decide +kernel
#print axioms firstPortValue69_2_7

theorem firstPortKey69_2_7 : decide (((69,⟨3,1,1,1,2,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem201)
#print axioms firstPortKey69_2_7

theorem firstPortValues69Part2 : firstR69Part2.all firstRowOk = true := by
  simp only [firstR69Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_2_0, firstPortValue69_2_1, firstPortValue69_2_2, firstPortValue69_2_3, firstPortValue69_2_4, firstPortValue69_2_5, firstPortValue69_2_6, firstPortValue69_2_7]
#print axioms firstPortValues69Part2

theorem firstPortKeys69Part2 : firstR69Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_2_0, firstPortKey69_2_1, firstPortKey69_2_2, firstPortKey69_2_3, firstPortKey69_2_4, firstPortKey69_2_5, firstPortKey69_2_6, firstPortKey69_2_7, True.intro⟩
#print axioms firstPortKeys69Part2

theorem firstPortValue69_3_0 : firstRowOk ((69,⟨3,1,1,1,0,4⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,4⟩ : FirstRowKey) = firstBEntry202.1 from rfl, firstPortBLookup202]
  decide +kernel
#print axioms firstPortValue69_3_0

theorem firstPortKey69_3_0 : decide (((69,⟨3,1,1,1,0,4⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem202)
#print axioms firstPortKey69_3_0

theorem firstPortValue69_3_1 : firstRowOk ((69,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue69_3_1

theorem firstPortKey69_3_1 : decide (((69,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey69_3_1

theorem firstPortValue69_3_2 : firstRowOk ((69,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : FirstRowKey) = firstBEntry189.1 from rfl, firstPortBLookup189]
  decide +kernel
#print axioms firstPortValue69_3_2

theorem firstPortKey69_3_2 : decide (((69,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey69_3_2

theorem firstPortValue69_3_3 : firstRowOk ((69,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : FirstRowKey) = firstBEntry190.1 from rfl, firstPortBLookup190]
  decide +kernel
#print axioms firstPortValue69_3_3

theorem firstPortKey69_3_3 : decide (((69,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey69_3_3

theorem firstPortValue69_3_4 : firstRowOk ((69,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,3,0⟩ : FirstRowKey) = firstBEntry203.1 from rfl, firstPortBLookup203]
  decide +kernel
#print axioms firstPortValue69_3_4

theorem firstPortKey69_3_4 : decide (((69,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem203)
#print axioms firstPortKey69_3_4

theorem firstPortValue69_3_5 : firstRowOk ((69,⟨3,1,1,2,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,4,0⟩ : FirstRowKey) = firstBEntry204.1 from rfl, firstPortBLookup204]
  decide +kernel
#print axioms firstPortValue69_3_5

theorem firstPortKey69_3_5 : decide (((69,⟨3,1,1,2,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem204)
#print axioms firstPortKey69_3_5

theorem firstPortValue69_3_6 : firstRowOk ((69,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : FirstRowKey) = firstBEntry191.1 from rfl, firstPortBLookup191]
  decide +kernel
#print axioms firstPortValue69_3_6

theorem firstPortKey69_3_6 : decide (((69,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey69_3_6

theorem firstPortValue69_3_7 : firstRowOk ((69,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,1⟩ : FirstRowKey) = firstBEntry205.1 from rfl, firstPortBLookup205]
  decide +kernel
#print axioms firstPortValue69_3_7

theorem firstPortKey69_3_7 : decide (((69,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem205)
#print axioms firstPortKey69_3_7

theorem firstPortValues69Part3 : firstR69Part3.all firstRowOk = true := by
  simp only [firstR69Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_3_0, firstPortValue69_3_1, firstPortValue69_3_2, firstPortValue69_3_3, firstPortValue69_3_4, firstPortValue69_3_5, firstPortValue69_3_6, firstPortValue69_3_7]
#print axioms firstPortValues69Part3

theorem firstPortKeys69Part3 : firstR69Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_3_0, firstPortKey69_3_1, firstPortKey69_3_2, firstPortKey69_3_3, firstPortKey69_3_4, firstPortKey69_3_5, firstPortKey69_3_6, firstPortKey69_3_7, True.intro⟩
#print axioms firstPortKeys69Part3

theorem firstPortValue69_4_0 : firstRowOk ((69,⟨3,1,1,2,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,1⟩ : FirstRowKey) = firstBEntry206.1 from rfl, firstPortBLookup206]
  decide +kernel
#print axioms firstPortValue69_4_0

theorem firstPortKey69_4_0 : decide (((69,⟨3,1,1,2,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem206)
#print axioms firstPortKey69_4_0

theorem firstPortValue69_4_1 : firstRowOk ((69,⟨3,1,1,2,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,2⟩ : FirstRowKey) = firstBEntry207.1 from rfl, firstPortBLookup207]
  decide +kernel
#print axioms firstPortValue69_4_1

theorem firstPortKey69_4_1 : decide (((69,⟨3,1,1,2,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem207)
#print axioms firstPortKey69_4_1

theorem firstPortValue69_4_2 : firstRowOk ((69,⟨3,1,1,3,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,3,0,0⟩ : FirstRowKey) = firstBEntry208.1 from rfl, firstPortBLookup208]
  decide +kernel
#print axioms firstPortValue69_4_2

theorem firstPortKey69_4_2 : decide (((69,⟨3,1,1,3,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem208)
#print axioms firstPortKey69_4_2

theorem firstPortValue69_4_3 : firstRowOk ((69,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue69_4_3

theorem firstPortKey69_4_3 : decide (((69,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey69_4_3

theorem firstPortValue69_4_4 : firstRowOk ((69,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue69_4_4

theorem firstPortKey69_4_4 : decide (((69,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey69_4_4

theorem firstPortValue69_4_5 : firstRowOk ((69,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue69_4_5

theorem firstPortKey69_4_5 : decide (((69,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey69_4_5

theorem firstPortValue69_4_6 : firstRowOk ((69,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : FirstRowKey) = firstBEntry171.1 from rfl, firstPortBLookup171]
  decide +kernel
#print axioms firstPortValue69_4_6

theorem firstPortKey69_4_6 : decide (((69,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey69_4_6

theorem firstPortValue69_4_7 : firstRowOk ((69,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,0⟩ : FirstRowKey) = firstBEntry179.1 from rfl, firstPortBLookup179]
  decide +kernel
#print axioms firstPortValue69_4_7

theorem firstPortKey69_4_7 : decide (((69,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey69_4_7

theorem firstPortValues69Part4 : firstR69Part4.all firstRowOk = true := by
  simp only [firstR69Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_4_0, firstPortValue69_4_1, firstPortValue69_4_2, firstPortValue69_4_3, firstPortValue69_4_4, firstPortValue69_4_5, firstPortValue69_4_6, firstPortValue69_4_7]
#print axioms firstPortValues69Part4

theorem firstPortKeys69Part4 : firstR69Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_4_0, firstPortKey69_4_1, firstPortKey69_4_2, firstPortKey69_4_3, firstPortKey69_4_4, firstPortKey69_4_5, firstPortKey69_4_6, firstPortKey69_4_7, True.intro⟩
#print axioms firstPortKeys69Part4

theorem firstPortValue69_5_0 : firstRowOk ((69,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,5,0⟩ : FirstRowKey) = firstBEntry192.1 from rfl, firstPortBLookup192]
  decide +kernel
#print axioms firstPortValue69_5_0

theorem firstPortKey69_5_0 : decide (((69,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem192)
#print axioms firstPortKey69_5_0

theorem firstPortValue69_5_1 : firstRowOk ((69,⟨3,1,2,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,6,0⟩ : FirstRowKey) = firstBEntry209.1 from rfl, firstPortBLookup209]
  decide +kernel
#print axioms firstPortValue69_5_1

theorem firstPortKey69_5_1 : decide (((69,⟨3,1,2,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem209)
#print axioms firstPortKey69_5_1

theorem firstPortValue69_5_2 : firstRowOk ((69,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue69_5_2

theorem firstPortKey69_5_2 : decide (((69,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey69_5_2

theorem firstPortValue69_5_3 : firstRowOk ((69,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : FirstRowKey) = firstBEntry172.1 from rfl, firstPortBLookup172]
  decide +kernel
#print axioms firstPortValue69_5_3

theorem firstPortKey69_5_3 : decide (((69,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey69_5_3

theorem firstPortValue69_5_4 : firstRowOk ((69,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,1⟩ : FirstRowKey) = firstBEntry180.1 from rfl, firstPortBLookup180]
  decide +kernel
#print axioms firstPortValue69_5_4

theorem firstPortKey69_5_4 : decide (((69,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey69_5_4

theorem firstPortValue69_5_5 : firstRowOk ((69,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,1⟩ : FirstRowKey) = firstBEntry193.1 from rfl, firstPortBLookup193]
  decide +kernel
#print axioms firstPortValue69_5_5

theorem firstPortKey69_5_5 : decide (((69,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem193)
#print axioms firstPortKey69_5_5

theorem firstPortValue69_5_6 : firstRowOk ((69,⟨3,1,2,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,1⟩ : FirstRowKey) = firstBEntry210.1 from rfl, firstPortBLookup210]
  decide +kernel
#print axioms firstPortValue69_5_6

theorem firstPortKey69_5_6 : decide (((69,⟨3,1,2,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem210)
#print axioms firstPortKey69_5_6

theorem firstPortValue69_5_7 : firstRowOk ((69,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,2⟩ : FirstRowKey) = firstBEntry181.1 from rfl, firstPortBLookup181]
  decide +kernel
#print axioms firstPortValue69_5_7

theorem firstPortKey69_5_7 : decide (((69,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey69_5_7

theorem firstPortValues69Part5 : firstR69Part5.all firstRowOk = true := by
  simp only [firstR69Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_5_0, firstPortValue69_5_1, firstPortValue69_5_2, firstPortValue69_5_3, firstPortValue69_5_4, firstPortValue69_5_5, firstPortValue69_5_6, firstPortValue69_5_7]
#print axioms firstPortValues69Part5

theorem firstPortKeys69Part5 : firstR69Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_5_0, firstPortKey69_5_1, firstPortKey69_5_2, firstPortKey69_5_3, firstPortKey69_5_4, firstPortKey69_5_5, firstPortKey69_5_6, firstPortKey69_5_7, True.intro⟩
#print axioms firstPortKeys69Part5

theorem firstPortValue69_6_0 : firstRowOk ((69,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,2⟩ : FirstRowKey) = firstBEntry194.1 from rfl, firstPortBLookup194]
  decide +kernel
#print axioms firstPortValue69_6_0

theorem firstPortKey69_6_0 : decide (((69,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem194)
#print axioms firstPortKey69_6_0

theorem firstPortValue69_6_1 : firstRowOk ((69,⟨3,1,2,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,2⟩ : FirstRowKey) = firstBEntry211.1 from rfl, firstPortBLookup211]
  decide +kernel
#print axioms firstPortValue69_6_1

theorem firstPortKey69_6_1 : decide (((69,⟨3,1,2,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem211)
#print axioms firstPortKey69_6_1

theorem firstPortValue69_6_2 : firstRowOk ((69,⟨3,1,2,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,3⟩ : FirstRowKey) = firstBEntry212.1 from rfl, firstPortBLookup212]
  decide +kernel
#print axioms firstPortValue69_6_2

theorem firstPortKey69_6_2 : decide (((69,⟨3,1,2,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem212)
#print axioms firstPortKey69_6_2

theorem firstPortValue69_6_3 : firstRowOk ((69,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : FirstRowKey) = firstBEntry167.1 from rfl, firstPortBLookup167]
  decide +kernel
#print axioms firstPortValue69_6_3

theorem firstPortKey69_6_3 : decide (((69,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey69_6_3

theorem firstPortValue69_6_4 : firstRowOk ((69,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,0⟩ : FirstRowKey) = firstBEntry173.1 from rfl, firstPortBLookup173]
  decide +kernel
#print axioms firstPortValue69_6_4

theorem firstPortKey69_6_4 : decide (((69,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey69_6_4

theorem firstPortValue69_6_5 : firstRowOk ((69,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,2,0⟩ : FirstRowKey) = firstBEntry182.1 from rfl, firstPortBLookup182]
  decide +kernel
#print axioms firstPortValue69_6_5

theorem firstPortKey69_6_5 : decide (((69,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem182)
#print axioms firstPortKey69_6_5

theorem firstPortValue69_6_6 : firstRowOk ((69,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,3,0⟩ : FirstRowKey) = firstBEntry195.1 from rfl, firstPortBLookup195]
  decide +kernel
#print axioms firstPortValue69_6_6

theorem firstPortKey69_6_6 : decide (((69,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem195)
#print axioms firstPortKey69_6_6

theorem firstPortValue69_6_7 : firstRowOk ((69,⟨3,1,3,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,4,0⟩ : FirstRowKey) = firstBEntry213.1 from rfl, firstPortBLookup213]
  decide +kernel
#print axioms firstPortValue69_6_7

theorem firstPortKey69_6_7 : decide (((69,⟨3,1,3,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem213)
#print axioms firstPortKey69_6_7

theorem firstPortValues69Part6 : firstR69Part6.all firstRowOk = true := by
  simp only [firstR69Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_6_0, firstPortValue69_6_1, firstPortValue69_6_2, firstPortValue69_6_3, firstPortValue69_6_4, firstPortValue69_6_5, firstPortValue69_6_6, firstPortValue69_6_7]
#print axioms firstPortValues69Part6

theorem firstPortKeys69Part6 : firstR69Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_6_0, firstPortKey69_6_1, firstPortKey69_6_2, firstPortKey69_6_3, firstPortKey69_6_4, firstPortKey69_6_5, firstPortKey69_6_6, firstPortKey69_6_7, True.intro⟩
#print axioms firstPortKeys69Part6

theorem firstPortValue69_7_0 : firstRowOk ((69,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,1⟩ : FirstRowKey) = firstBEntry183.1 from rfl, firstPortBLookup183]
  decide +kernel
#print axioms firstPortValue69_7_0

theorem firstPortKey69_7_0 : decide (((69,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem183)
#print axioms firstPortKey69_7_0

theorem firstPortValue69_7_1 : firstRowOk ((69,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,1⟩ : FirstRowKey) = firstBEntry196.1 from rfl, firstPortBLookup196]
  decide +kernel
#print axioms firstPortValue69_7_1

theorem firstPortKey69_7_1 : decide (((69,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem196)
#print axioms firstPortKey69_7_1

theorem firstPortValue69_7_2 : firstRowOk ((69,⟨3,1,3,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,2,1⟩ : FirstRowKey) = firstBEntry214.1 from rfl, firstPortBLookup214]
  decide +kernel
#print axioms firstPortValue69_7_2

theorem firstPortKey69_7_2 : decide (((69,⟨3,1,3,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem214)
#print axioms firstPortKey69_7_2

theorem firstPortValue69_7_3 : firstRowOk ((69,⟨3,1,3,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,2⟩ : FirstRowKey) = firstBEntry215.1 from rfl, firstPortBLookup215]
  decide +kernel
#print axioms firstPortValue69_7_3

theorem firstPortKey69_7_3 : decide (((69,⟨3,1,3,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem215)
#print axioms firstPortKey69_7_3

theorem firstPortValue69_7_4 : firstRowOk ((69,⟨3,1,3,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,2,0,0⟩ : FirstRowKey) = firstBEntry216.1 from rfl, firstPortBLookup216]
  decide +kernel
#print axioms firstPortValue69_7_4

theorem firstPortKey69_7_4 : decide (((69,⟨3,1,3,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem216)
#print axioms firstPortKey69_7_4

theorem firstPortValue69_7_5 : firstRowOk ((69,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,4,1,0,0⟩ : FirstRowKey) = firstBEntry184.1 from rfl, firstPortBLookup184]
  decide +kernel
#print axioms firstPortValue69_7_5

theorem firstPortKey69_7_5 : decide (((69,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem184)
#print axioms firstPortKey69_7_5

theorem firstPortValue69_7_6 : firstRowOk ((69,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,4,1,1,0⟩ : FirstRowKey) = firstBEntry197.1 from rfl, firstPortBLookup197]
  decide +kernel
#print axioms firstPortValue69_7_6

theorem firstPortKey69_7_6 : decide (((69,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem197)
#print axioms firstPortKey69_7_6

theorem firstPortValue69_7_7 : firstRowOk ((69,⟨3,1,4,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,4,1,2,0⟩ : FirstRowKey) = firstBEntry217.1 from rfl, firstPortBLookup217]
  decide +kernel
#print axioms firstPortValue69_7_7

theorem firstPortKey69_7_7 : decide (((69,⟨3,1,4,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem217)
#print axioms firstPortKey69_7_7

theorem firstPortValues69Part7 : firstR69Part7.all firstRowOk = true := by
  simp only [firstR69Part7, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_7_0, firstPortValue69_7_1, firstPortValue69_7_2, firstPortValue69_7_3, firstPortValue69_7_4, firstPortValue69_7_5, firstPortValue69_7_6, firstPortValue69_7_7]
#print axioms firstPortValues69Part7

theorem firstPortKeys69Part7 : firstR69Part7.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_7_0, firstPortKey69_7_1, firstPortKey69_7_2, firstPortKey69_7_3, firstPortKey69_7_4, firstPortKey69_7_5, firstPortKey69_7_6, firstPortKey69_7_7, True.intro⟩
#print axioms firstPortKeys69Part7

theorem firstPortValue69_8_0 : firstRowOk ((69,⟨3,1,4,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,4,1,0,1⟩ : FirstRowKey) = firstBEntry218.1 from rfl, firstPortBLookup218]
  decide +kernel
#print axioms firstPortValue69_8_0

theorem firstPortKey69_8_0 : decide (((69,⟨3,1,4,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem218)
#print axioms firstPortKey69_8_0

theorem firstPortValue69_8_1 : firstRowOk ((69,⟨3,1,5,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,5,1,0,0⟩ : FirstRowKey) = firstBEntry219.1 from rfl, firstPortBLookup219]
  decide +kernel
#print axioms firstPortValue69_8_1

theorem firstPortKey69_8_1 : decide (((69,⟨3,1,5,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem219)
#print axioms firstPortKey69_8_1

theorem firstPortValues69Part8 : firstR69Part8.all firstRowOk = true := by
  simp only [firstR69Part8, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_8_0, firstPortValue69_8_1]
#print axioms firstPortValues69Part8

theorem firstPortKeys69Part8 : firstR69Part8.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_8_0, firstPortKey69_8_1, True.intro⟩
#print axioms firstPortKeys69Part8

theorem firstPortValues69 : firstR69.all firstRowOk = true := by
  simp only [firstR69, List.all_append, Bool.true_and, firstPortValues69Part0, firstPortValues69Part1, firstPortValues69Part2, firstPortValues69Part3, firstPortValues69Part4, firstPortValues69Part5, firstPortValues69Part6, firstPortValues69Part7, firstPortValues69Part8]
#print axioms firstPortValues69

theorem firstPortKeys69 : firstR69.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69, List.all_append, Bool.true_and, firstPortKeys69Part0, firstPortKeys69Part1, firstPortKeys69Part2, firstPortKeys69Part3, firstPortKeys69Part4, firstPortKeys69Part5, firstPortKeys69Part6, firstPortKeys69Part7, firstPortKeys69Part8]
#print axioms firstPortKeys69

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue70_0_0 : firstRowOk ((70,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue70_0_0

theorem firstPortKey70_0_0 : decide (((70,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey70_0_0

theorem firstPortValue70_0_1 : firstRowOk ((70,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue70_0_1

theorem firstPortKey70_0_1 : decide (((70,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey70_0_1

theorem firstPortValue70_0_2 : firstRowOk ((70,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue70_0_2

theorem firstPortKey70_0_2 : decide (((70,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey70_0_2

theorem firstPortValue70_0_3 : firstRowOk ((70,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue70_0_3

theorem firstPortKey70_0_3 : decide (((70,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey70_0_3

theorem firstPortValue70_0_4 : firstRowOk ((70,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue70_0_4

theorem firstPortKey70_0_4 : decide (((70,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey70_0_4

theorem firstPortValue70_0_5 : firstRowOk ((70,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry115.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup115]
  decide +kernel
#print axioms firstPortValue70_0_5

theorem firstPortKey70_0_5 : decide (((70,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey70_0_5

theorem firstPortValue70_0_6 : firstRowOk ((70,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry116.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup116]
  decide +kernel
#print axioms firstPortValue70_0_6

theorem firstPortKey70_0_6 : decide (((70,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem116)
#print axioms firstPortKey70_0_6

theorem firstPortValue70_0_7 : firstRowOk ((70,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue70_0_7

theorem firstPortKey70_0_7 : decide (((70,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey70_0_7

theorem firstPortValues70Part0 : firstR70Part0.all firstRowOk = true := by
  simp only [firstR70Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_0_0, firstPortValue70_0_1, firstPortValue70_0_2, firstPortValue70_0_3, firstPortValue70_0_4, firstPortValue70_0_5, firstPortValue70_0_6, firstPortValue70_0_7]
#print axioms firstPortValues70Part0

theorem firstPortKeys70Part0 : firstR70Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_0_0, firstPortKey70_0_1, firstPortKey70_0_2, firstPortKey70_0_3, firstPortKey70_0_4, firstPortKey70_0_5, firstPortKey70_0_6, firstPortKey70_0_7, True.intro⟩
#print axioms firstPortKeys70Part0

theorem firstPortValue70_1_0 : firstRowOk ((70,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue70_1_0

theorem firstPortKey70_1_0 : decide (((70,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey70_1_0

theorem firstPortValue70_1_1 : firstRowOk ((70,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue70_1_1

theorem firstPortKey70_1_1 : decide (((70,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey70_1_1

theorem firstPortValue70_1_2 : firstRowOk ((70,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry121.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup121]
  decide +kernel
#print axioms firstPortValue70_1_2

theorem firstPortKey70_1_2 : decide (((70,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey70_1_2

theorem firstPortValue70_1_3 : firstRowOk ((70,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry122.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup122]
  decide +kernel
#print axioms firstPortValue70_1_3

theorem firstPortKey70_1_3 : decide (((70,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem122)
#print axioms firstPortKey70_1_3

theorem firstPortValue70_1_4 : firstRowOk ((70,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue70_1_4

theorem firstPortKey70_1_4 : decide (((70,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey70_1_4

theorem firstPortValue70_1_5 : firstRowOk ((70,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry125.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup125]
  decide +kernel
#print axioms firstPortValue70_1_5

theorem firstPortKey70_1_5 : decide (((70,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey70_1_5

theorem firstPortValue70_1_6 : firstRowOk ((70,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry126.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup126]
  decide +kernel
#print axioms firstPortValue70_1_6

theorem firstPortKey70_1_6 : decide (((70,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem126)
#print axioms firstPortKey70_1_6

theorem firstPortValue70_1_7 : firstRowOk ((70,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry128.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup128]
  decide +kernel
#print axioms firstPortValue70_1_7

theorem firstPortKey70_1_7 : decide (((70,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem128)
#print axioms firstPortKey70_1_7

theorem firstPortValues70Part1 : firstR70Part1.all firstRowOk = true := by
  simp only [firstR70Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_1_0, firstPortValue70_1_1, firstPortValue70_1_2, firstPortValue70_1_3, firstPortValue70_1_4, firstPortValue70_1_5, firstPortValue70_1_6, firstPortValue70_1_7]
#print axioms firstPortValues70Part1

theorem firstPortKeys70Part1 : firstR70Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_1_0, firstPortKey70_1_1, firstPortKey70_1_2, firstPortKey70_1_3, firstPortKey70_1_4, firstPortKey70_1_5, firstPortKey70_1_6, firstPortKey70_1_7, True.intro⟩
#print axioms firstPortKeys70Part1

theorem firstPortValue70_2_0 : firstRowOk ((70,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry130.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup130]
  decide +kernel
#print axioms firstPortValue70_2_0

theorem firstPortKey70_2_0 : decide (((70,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey70_2_0

theorem firstPortValue70_2_1 : firstRowOk ((70,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry131.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup131]
  decide +kernel
#print axioms firstPortValue70_2_1

theorem firstPortKey70_2_1 : decide (((70,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem131)
#print axioms firstPortKey70_2_1

theorem firstPortValue70_2_2 : firstRowOk ((70,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry134.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue70_2_2

theorem firstPortKey70_2_2 : decide (((70,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey70_2_2

theorem firstPortValue70_2_3 : firstRowOk ((70,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry135.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue70_2_3

theorem firstPortKey70_2_3 : decide (((70,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey70_2_3

theorem firstPortValue70_2_4 : firstRowOk ((70,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry136.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup136]
  decide +kernel
#print axioms firstPortValue70_2_4

theorem firstPortKey70_2_4 : decide (((70,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem136)
#print axioms firstPortKey70_2_4

theorem firstPortValue70_2_5 : firstRowOk ((70,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry137.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup137]
  decide +kernel
#print axioms firstPortValue70_2_5

theorem firstPortKey70_2_5 : decide (((70,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem137)
#print axioms firstPortKey70_2_5

theorem firstPortValue70_2_6 : firstRowOk ((70,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry140.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup140]
  decide +kernel
#print axioms firstPortValue70_2_6

theorem firstPortKey70_2_6 : decide (((70,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem140)
#print axioms firstPortKey70_2_6

theorem firstPortValue70_2_7 : firstRowOk ((70,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry141.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup141]
  decide +kernel
#print axioms firstPortValue70_2_7

theorem firstPortKey70_2_7 : decide (((70,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem141)
#print axioms firstPortKey70_2_7

theorem firstPortValues70Part2 : firstR70Part2.all firstRowOk = true := by
  simp only [firstR70Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_2_0, firstPortValue70_2_1, firstPortValue70_2_2, firstPortValue70_2_3, firstPortValue70_2_4, firstPortValue70_2_5, firstPortValue70_2_6, firstPortValue70_2_7]
#print axioms firstPortValues70Part2

theorem firstPortKeys70Part2 : firstR70Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_2_0, firstPortKey70_2_1, firstPortKey70_2_2, firstPortKey70_2_3, firstPortKey70_2_4, firstPortKey70_2_5, firstPortKey70_2_6, firstPortKey70_2_7, True.intro⟩
#print axioms firstPortKeys70Part2

theorem firstPortValue70_3_0 : firstRowOk ((70,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry146.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup146]
  decide +kernel
#print axioms firstPortValue70_3_0

theorem firstPortKey70_3_0 : decide (((70,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem146)
#print axioms firstPortKey70_3_0

theorem firstPortValue70_3_1 : firstRowOk ((70,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue70_3_1

theorem firstPortKey70_3_1 : decide (((70,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey70_3_1

theorem firstPortValue70_3_2 : firstRowOk ((70,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue70_3_2

theorem firstPortKey70_3_2 : decide (((70,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey70_3_2

theorem firstPortValues70Part3 : firstR70Part3.all firstRowOk = true := by
  simp only [firstR70Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_3_0, firstPortValue70_3_1, firstPortValue70_3_2]
#print axioms firstPortValues70Part3

theorem firstPortKeys70Part3 : firstR70Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_3_0, firstPortKey70_3_1, firstPortKey70_3_2, True.intro⟩
#print axioms firstPortKeys70Part3

theorem firstPortValues70 : firstR70.all firstRowOk = true := by
  simp only [firstR70, List.all_append, Bool.true_and, firstPortValues70Part0, firstPortValues70Part1, firstPortValues70Part2, firstPortValues70Part3]
#print axioms firstPortValues70

theorem firstPortKeys70 : firstR70.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70, List.all_append, Bool.true_and, firstPortKeys70Part0, firstPortKeys70Part1, firstPortKeys70Part2, firstPortKeys70Part3]
#print axioms firstPortKeys70

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue71_0_0 : firstRowOk ((71,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue71_0_0

theorem firstPortKey71_0_0 : decide (((71,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey71_0_0

theorem firstPortValue71_0_1 : firstRowOk ((71,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue71_0_1

theorem firstPortKey71_0_1 : decide (((71,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey71_0_1

theorem firstPortValue71_0_2 : firstRowOk ((71,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue71_0_2

theorem firstPortKey71_0_2 : decide (((71,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey71_0_2

theorem firstPortValue71_0_3 : firstRowOk ((71,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue71_0_3

theorem firstPortKey71_0_3 : decide (((71,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey71_0_3

theorem firstPortValue71_0_4 : firstRowOk ((71,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue71_0_4

theorem firstPortKey71_0_4 : decide (((71,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey71_0_4

theorem firstPortValue71_0_5 : firstRowOk ((71,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue71_0_5

theorem firstPortKey71_0_5 : decide (((71,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey71_0_5

theorem firstPortValue71_0_6 : firstRowOk ((71,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue71_0_6

theorem firstPortKey71_0_6 : decide (((71,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey71_0_6

theorem firstPortValue71_0_7 : firstRowOk ((71,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue71_0_7

theorem firstPortKey71_0_7 : decide (((71,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey71_0_7

theorem firstPortValues71Part0 : firstR71Part0.all firstRowOk = true := by
  simp only [firstR71Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue71_0_0, firstPortValue71_0_1, firstPortValue71_0_2, firstPortValue71_0_3, firstPortValue71_0_4, firstPortValue71_0_5, firstPortValue71_0_6, firstPortValue71_0_7]
#print axioms firstPortValues71Part0

theorem firstPortKeys71Part0 : firstR71Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey71_0_0, firstPortKey71_0_1, firstPortKey71_0_2, firstPortKey71_0_3, firstPortKey71_0_4, firstPortKey71_0_5, firstPortKey71_0_6, firstPortKey71_0_7, True.intro⟩
#print axioms firstPortKeys71Part0

theorem firstPortValue71_1_0 : firstRowOk ((71,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue71_1_0

theorem firstPortKey71_1_0 : decide (((71,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey71_1_0

theorem firstPortValue71_1_1 : firstRowOk ((71,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry134.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue71_1_1

theorem firstPortKey71_1_1 : decide (((71,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey71_1_1

theorem firstPortValue71_1_2 : firstRowOk ((71,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry135.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue71_1_2

theorem firstPortKey71_1_2 : decide (((71,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey71_1_2

theorem firstPortValue71_1_3 : firstRowOk ((71,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue71_1_3

theorem firstPortKey71_1_3 : decide (((71,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey71_1_3

theorem firstPortValue71_1_4 : firstRowOk ((71,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue71_1_4

theorem firstPortKey71_1_4 : decide (((71,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey71_1_4

theorem firstPortValue71_1_5 : firstRowOk ((71,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue71_1_5

theorem firstPortKey71_1_5 : decide (((71,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey71_1_5

theorem firstPortValue71_1_6 : firstRowOk ((71,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue71_1_6

theorem firstPortKey71_1_6 : decide (((71,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey71_1_6

theorem firstPortValues71Part1 : firstR71Part1.all firstRowOk = true := by
  simp only [firstR71Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue71_1_0, firstPortValue71_1_1, firstPortValue71_1_2, firstPortValue71_1_3, firstPortValue71_1_4, firstPortValue71_1_5, firstPortValue71_1_6]
#print axioms firstPortValues71Part1

theorem firstPortKeys71Part1 : firstR71Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey71_1_0, firstPortKey71_1_1, firstPortKey71_1_2, firstPortKey71_1_3, firstPortKey71_1_4, firstPortKey71_1_5, firstPortKey71_1_6, True.intro⟩
#print axioms firstPortKeys71Part1

theorem firstPortValues71 : firstR71.all firstRowOk = true := by
  simp only [firstR71, List.all_append, Bool.true_and, firstPortValues71Part0, firstPortValues71Part1]
#print axioms firstPortValues71

theorem firstPortKeys71 : firstR71.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71, List.all_append, Bool.true_and, firstPortKeys71Part0, firstPortKeys71Part1]
#print axioms firstPortKeys71

end Conjectures.Erdos.P931.FourThree
