module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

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
