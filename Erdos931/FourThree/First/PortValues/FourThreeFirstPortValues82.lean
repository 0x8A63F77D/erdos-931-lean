module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue82_0_0 : firstRowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue82_0_0

theorem firstPortKey82_0_0 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey82_0_0

theorem firstPortValue82_0_1 : firstRowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue82_0_1

theorem firstPortKey82_0_1 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey82_0_1

theorem firstPortValue82_0_2 : firstRowOk ((82,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue82_0_2

theorem firstPortKey82_0_2 : decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey82_0_2

theorem firstPortValue82_0_3 : firstRowOk ((82,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue82_0_3

theorem firstPortKey82_0_3 : decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey82_0_3

theorem firstPortValue82_0_4 : firstRowOk ((82,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue82_0_4

theorem firstPortKey82_0_4 : decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey82_0_4

theorem firstPortValue82_0_5 : firstRowOk ((82,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue82_0_5

theorem firstPortKey82_0_5 : decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey82_0_5

theorem firstPortValue82_0_6 : firstRowOk ((82,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue82_0_6

theorem firstPortKey82_0_6 : decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey82_0_6

theorem firstPortValue82_0_7 : firstRowOk ((82,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue82_0_7

theorem firstPortKey82_0_7 : decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey82_0_7

theorem firstPortValues82Part0 : firstR82Part0.all firstRowOk = true := by
  simp only [firstR82Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue82_0_0, firstPortValue82_0_1, firstPortValue82_0_2, firstPortValue82_0_3, firstPortValue82_0_4, firstPortValue82_0_5, firstPortValue82_0_6, firstPortValue82_0_7]
#print axioms firstPortValues82Part0

theorem firstPortKeys82Part0 : firstR82Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR82Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey82_0_0, firstPortKey82_0_1, firstPortKey82_0_2, firstPortKey82_0_3, firstPortKey82_0_4, firstPortKey82_0_5, firstPortKey82_0_6, firstPortKey82_0_7, True.intro⟩
#print axioms firstPortKeys82Part0

theorem firstPortValue82_1_0 : firstRowOk ((82,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue82_1_0

theorem firstPortKey82_1_0 : decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey82_1_0

theorem firstPortValue82_1_1 : firstRowOk ((82,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue82_1_1

theorem firstPortKey82_1_1 : decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey82_1_1

theorem firstPortValue82_1_2 : firstRowOk ((82,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue82_1_2

theorem firstPortKey82_1_2 : decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey82_1_2

theorem firstPortValue82_1_3 : firstRowOk ((82,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue82_1_3

theorem firstPortKey82_1_3 : decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey82_1_3

theorem firstPortValue82_1_4 : firstRowOk ((82,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue82_1_4

theorem firstPortKey82_1_4 : decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey82_1_4

theorem firstPortValue82_1_5 : firstRowOk ((82,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue82_1_5

theorem firstPortKey82_1_5 : decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey82_1_5

theorem firstPortValue82_1_6 : firstRowOk ((82,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue82_1_6

theorem firstPortKey82_1_6 : decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey82_1_6

theorem firstPortValues82Part1 : firstR82Part1.all firstRowOk = true := by
  simp only [firstR82Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue82_1_0, firstPortValue82_1_1, firstPortValue82_1_2, firstPortValue82_1_3, firstPortValue82_1_4, firstPortValue82_1_5, firstPortValue82_1_6]
#print axioms firstPortValues82Part1

theorem firstPortKeys82Part1 : firstR82Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR82Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey82_1_0, firstPortKey82_1_1, firstPortKey82_1_2, firstPortKey82_1_3, firstPortKey82_1_4, firstPortKey82_1_5, firstPortKey82_1_6, True.intro⟩
#print axioms firstPortKeys82Part1

theorem firstPortValues82 : firstR82.all firstRowOk = true := by
  simp only [firstR82, List.all_append, Bool.true_and, firstPortValues82Part0, firstPortValues82Part1]
#print axioms firstPortValues82

theorem firstPortKeys82 : firstR82.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR82, List.all_append, Bool.true_and, firstPortKeys82Part0, firstPortKeys82Part1]
#print axioms firstPortKeys82

end Conjectures.Erdos.P931.FourThree
