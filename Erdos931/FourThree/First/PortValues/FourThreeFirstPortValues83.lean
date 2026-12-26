module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue83_0_0 : firstRowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue83_0_0

theorem firstPortKey83_0_0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey83_0_0

theorem firstPortValue83_0_1 : firstRowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue83_0_1

theorem firstPortKey83_0_1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey83_0_1

theorem firstPortValue83_0_2 : firstRowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue83_0_2

theorem firstPortKey83_0_2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey83_0_2

theorem firstPortValue83_0_3 : firstRowOk ((83,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue83_0_3

theorem firstPortKey83_0_3 : decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey83_0_3

theorem firstPortValue83_0_4 : firstRowOk ((83,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue83_0_4

theorem firstPortKey83_0_4 : decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey83_0_4

theorem firstPortValue83_0_5 : firstRowOk ((83,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue83_0_5

theorem firstPortKey83_0_5 : decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey83_0_5

theorem firstPortValue83_0_6 : firstRowOk ((83,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : FirstRowKey) = firstBEntry174.1 from rfl, firstPortBLookup174]
  decide +kernel
#print axioms firstPortValue83_0_6

theorem firstPortKey83_0_6 : decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey83_0_6

theorem firstPortValue83_0_7 : firstRowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue83_0_7

theorem firstPortKey83_0_7 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey83_0_7

theorem firstPortValues83Part0 : firstR83Part0.all firstRowOk = true := by
  simp only [firstR83Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue83_0_0, firstPortValue83_0_1, firstPortValue83_0_2, firstPortValue83_0_3, firstPortValue83_0_4, firstPortValue83_0_5, firstPortValue83_0_6, firstPortValue83_0_7]
#print axioms firstPortValues83Part0

theorem firstPortKeys83Part0 : firstR83Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey83_0_0, firstPortKey83_0_1, firstPortKey83_0_2, firstPortKey83_0_3, firstPortKey83_0_4, firstPortKey83_0_5, firstPortKey83_0_6, firstPortKey83_0_7, True.intro⟩
#print axioms firstPortKeys83Part0

theorem firstPortValue83_1_0 : firstRowOk ((83,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue83_1_0

theorem firstPortKey83_1_0 : decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey83_1_0

theorem firstPortValue83_1_1 : firstRowOk ((83,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue83_1_1

theorem firstPortKey83_1_1 : decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey83_1_1

theorem firstPortValue83_1_2 : firstRowOk ((83,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue83_1_2

theorem firstPortKey83_1_2 : decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey83_1_2

theorem firstPortValue83_1_3 : firstRowOk ((83,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : FirstRowKey) = firstBEntry175.1 from rfl, firstPortBLookup175]
  decide +kernel
#print axioms firstPortValue83_1_3

theorem firstPortKey83_1_3 : decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey83_1_3

theorem firstPortValue83_1_4 : firstRowOk ((83,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue83_1_4

theorem firstPortKey83_1_4 : decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey83_1_4

theorem firstPortValue83_1_5 : firstRowOk ((83,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue83_1_5

theorem firstPortKey83_1_5 : decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey83_1_5

theorem firstPortValue83_1_6 : firstRowOk ((83,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : FirstRowKey) = firstBEntry176.1 from rfl, firstPortBLookup176]
  decide +kernel
#print axioms firstPortValue83_1_6

theorem firstPortKey83_1_6 : decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey83_1_6

theorem firstPortValue83_1_7 : firstRowOk ((83,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : FirstRowKey) = firstBEntry177.1 from rfl, firstPortBLookup177]
  decide +kernel
#print axioms firstPortValue83_1_7

theorem firstPortKey83_1_7 : decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey83_1_7

theorem firstPortValues83Part1 : firstR83Part1.all firstRowOk = true := by
  simp only [firstR83Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue83_1_0, firstPortValue83_1_1, firstPortValue83_1_2, firstPortValue83_1_3, firstPortValue83_1_4, firstPortValue83_1_5, firstPortValue83_1_6, firstPortValue83_1_7]
#print axioms firstPortValues83Part1

theorem firstPortKeys83Part1 : firstR83Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey83_1_0, firstPortKey83_1_1, firstPortKey83_1_2, firstPortKey83_1_3, firstPortKey83_1_4, firstPortKey83_1_5, firstPortKey83_1_6, firstPortKey83_1_7, True.intro⟩
#print axioms firstPortKeys83Part1

theorem firstPortValue83_2_0 : firstRowOk ((83,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue83_2_0

theorem firstPortKey83_2_0 : decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey83_2_0

theorem firstPortValue83_2_1 : firstRowOk ((83,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : FirstRowKey) = firstBEntry189.1 from rfl, firstPortBLookup189]
  decide +kernel
#print axioms firstPortValue83_2_1

theorem firstPortKey83_2_1 : decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey83_2_1

theorem firstPortValue83_2_2 : firstRowOk ((83,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : FirstRowKey) = firstBEntry190.1 from rfl, firstPortBLookup190]
  decide +kernel
#print axioms firstPortValue83_2_2

theorem firstPortKey83_2_2 : decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey83_2_2

theorem firstPortValue83_2_3 : firstRowOk ((83,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : FirstRowKey) = firstBEntry191.1 from rfl, firstPortBLookup191]
  decide +kernel
#print axioms firstPortValue83_2_3

theorem firstPortKey83_2_3 : decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey83_2_3

theorem firstPortValue83_2_4 : firstRowOk ((83,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue83_2_4

theorem firstPortKey83_2_4 : decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey83_2_4

theorem firstPortValue83_2_5 : firstRowOk ((83,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue83_2_5

theorem firstPortKey83_2_5 : decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey83_2_5

theorem firstPortValue83_2_6 : firstRowOk ((83,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue83_2_6

theorem firstPortKey83_2_6 : decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey83_2_6

theorem firstPortValue83_2_7 : firstRowOk ((83,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue83_2_7

theorem firstPortKey83_2_7 : decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey83_2_7

theorem firstPortValues83Part2 : firstR83Part2.all firstRowOk = true := by
  simp only [firstR83Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue83_2_0, firstPortValue83_2_1, firstPortValue83_2_2, firstPortValue83_2_3, firstPortValue83_2_4, firstPortValue83_2_5, firstPortValue83_2_6, firstPortValue83_2_7]
#print axioms firstPortValues83Part2

theorem firstPortKeys83Part2 : firstR83Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey83_2_0, firstPortKey83_2_1, firstPortKey83_2_2, firstPortKey83_2_3, firstPortKey83_2_4, firstPortKey83_2_5, firstPortKey83_2_6, firstPortKey83_2_7, True.intro⟩
#print axioms firstPortKeys83Part2

theorem firstPortValues83 : firstR83.all firstRowOk = true := by
  simp only [firstR83, List.all_append, Bool.true_and, firstPortValues83Part0, firstPortValues83Part1, firstPortValues83Part2]
#print axioms firstPortValues83

theorem firstPortKeys83 : firstR83.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83, List.all_append, Bool.true_and, firstPortKeys83Part0, firstPortKeys83Part1, firstPortKeys83Part2]
#print axioms firstPortKeys83

end Conjectures.Erdos.P931.FourThree
