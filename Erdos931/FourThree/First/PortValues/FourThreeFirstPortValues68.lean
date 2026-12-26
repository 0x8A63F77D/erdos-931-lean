module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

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
