module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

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
