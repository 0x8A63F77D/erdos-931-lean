module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue64_0_0 : firstRowOk ((64,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : FirstRowKey) = firstBEntry110.1 from rfl, firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue64_0_0

theorem firstPortKey64_0_0 : decide (((64,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey64_0_0

theorem firstPortValue64_0_1 : firstRowOk ((64,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : FirstRowKey) = firstBEntry111.1 from rfl, firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue64_0_1

theorem firstPortKey64_0_1 : decide (((64,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey64_0_1

theorem firstPortValue64_0_2 : firstRowOk ((64,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : FirstRowKey) = firstBEntry112.1 from rfl, firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue64_0_2

theorem firstPortKey64_0_2 : decide (((64,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey64_0_2

theorem firstPortValue64_0_3 : firstRowOk ((64,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : FirstRowKey) = firstBEntry113.1 from rfl, firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue64_0_3

theorem firstPortKey64_0_3 : decide (((64,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey64_0_3

theorem firstPortValue64_0_4 : firstRowOk ((64,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : FirstRowKey) = firstBEntry114.1 from rfl, firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue64_0_4

theorem firstPortKey64_0_4 : decide (((64,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey64_0_4

theorem firstPortValue64_0_5 : firstRowOk ((64,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,0⟩ : FirstRowKey) = firstBEntry115.1 from rfl, firstPortBLookup115]
  decide +kernel
#print axioms firstPortValue64_0_5

theorem firstPortKey64_0_5 : decide (((64,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey64_0_5

theorem firstPortValue64_0_6 : firstRowOk ((64,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : FirstRowKey) = firstBEntry118.1 from rfl, firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue64_0_6

theorem firstPortKey64_0_6 : decide (((64,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey64_0_6

theorem firstPortValue64_0_7 : firstRowOk ((64,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : FirstRowKey) = firstBEntry119.1 from rfl, firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue64_0_7

theorem firstPortKey64_0_7 : decide (((64,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey64_0_7

theorem firstPortValues64Part0 : firstR64Part0.all firstRowOk = true := by
  simp only [firstR64Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_0_0, firstPortValue64_0_1, firstPortValue64_0_2, firstPortValue64_0_3, firstPortValue64_0_4, firstPortValue64_0_5, firstPortValue64_0_6, firstPortValue64_0_7]
#print axioms firstPortValues64Part0

theorem firstPortKeys64Part0 : firstR64Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_0_0, firstPortKey64_0_1, firstPortKey64_0_2, firstPortKey64_0_3, firstPortKey64_0_4, firstPortKey64_0_5, firstPortKey64_0_6, firstPortKey64_0_7, True.intro⟩
#print axioms firstPortKeys64Part0

theorem firstPortValue64_1_0 : firstRowOk ((64,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : FirstRowKey) = firstBEntry120.1 from rfl, firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue64_1_0

theorem firstPortKey64_1_0 : decide (((64,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey64_1_0

theorem firstPortValue64_1_1 : firstRowOk ((64,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,1⟩ : FirstRowKey) = firstBEntry121.1 from rfl, firstPortBLookup121]
  decide +kernel
#print axioms firstPortValue64_1_1

theorem firstPortKey64_1_1 : decide (((64,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey64_1_1

theorem firstPortValue64_1_2 : firstRowOk ((64,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : FirstRowKey) = firstBEntry124.1 from rfl, firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue64_1_2

theorem firstPortKey64_1_2 : decide (((64,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey64_1_2

theorem firstPortValue64_1_3 : firstRowOk ((64,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,2⟩ : FirstRowKey) = firstBEntry125.1 from rfl, firstPortBLookup125]
  decide +kernel
#print axioms firstPortValue64_1_3

theorem firstPortKey64_1_3 : decide (((64,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey64_1_3

theorem firstPortValue64_1_4 : firstRowOk ((64,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : FirstRowKey) = firstBEntry134.1 from rfl, firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue64_1_4

theorem firstPortKey64_1_4 : decide (((64,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey64_1_4

theorem firstPortValue64_1_5 : firstRowOk ((64,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,0⟩ : FirstRowKey) = firstBEntry135.1 from rfl, firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue64_1_5

theorem firstPortKey64_1_5 : decide (((64,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey64_1_5

theorem firstPortValue64_1_6 : firstRowOk ((64,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,2,0⟩ : FirstRowKey) = firstBEntry136.1 from rfl, firstPortBLookup136]
  decide +kernel
#print axioms firstPortValue64_1_6

theorem firstPortKey64_1_6 : decide (((64,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem136)
#print axioms firstPortKey64_1_6

theorem firstPortValue64_1_7 : firstRowOk ((64,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,3,0⟩ : FirstRowKey) = firstBEntry137.1 from rfl, firstPortBLookup137]
  decide +kernel
#print axioms firstPortValue64_1_7

theorem firstPortKey64_1_7 : decide (((64,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem137)
#print axioms firstPortKey64_1_7

theorem firstPortValues64Part1 : firstR64Part1.all firstRowOk = true := by
  simp only [firstR64Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_1_0, firstPortValue64_1_1, firstPortValue64_1_2, firstPortValue64_1_3, firstPortValue64_1_4, firstPortValue64_1_5, firstPortValue64_1_6, firstPortValue64_1_7]
#print axioms firstPortValues64Part1

theorem firstPortKeys64Part1 : firstR64Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_1_0, firstPortKey64_1_1, firstPortKey64_1_2, firstPortKey64_1_3, firstPortKey64_1_4, firstPortKey64_1_5, firstPortKey64_1_6, firstPortKey64_1_7, True.intro⟩
#print axioms firstPortKeys64Part1

theorem firstPortValue64_2_0 : firstRowOk ((64,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,1⟩ : FirstRowKey) = firstBEntry140.1 from rfl, firstPortBLookup140]
  decide +kernel
#print axioms firstPortValue64_2_0

theorem firstPortKey64_2_0 : decide (((64,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem140)
#print axioms firstPortKey64_2_0

theorem firstPortValue64_2_1 : firstRowOk ((64,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,1⟩ : FirstRowKey) = firstBEntry141.1 from rfl, firstPortBLookup141]
  decide +kernel
#print axioms firstPortValue64_2_1

theorem firstPortKey64_2_1 : decide (((64,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem141)
#print axioms firstPortKey64_2_1

theorem firstPortValue64_2_2 : firstRowOk ((64,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,3,1,0,0⟩ : FirstRowKey) = firstBEntry146.1 from rfl, firstPortBLookup146]
  decide +kernel
#print axioms firstPortValue64_2_2

theorem firstPortKey64_2_2 : decide (((64,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem146)
#print axioms firstPortKey64_2_2

theorem firstPortValue64_2_3 : firstRowOk ((64,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,3,1,1,0⟩ : FirstRowKey) = firstBEntry147.1 from rfl, firstPortBLookup147]
  decide +kernel
#print axioms firstPortValue64_2_3

theorem firstPortKey64_2_3 : decide (((64,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem147)
#print axioms firstPortKey64_2_3

theorem firstPortValue64_2_4 : firstRowOk ((64,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue64_2_4

theorem firstPortKey64_2_4 : decide (((64,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey64_2_4

theorem firstPortValue64_2_5 : firstRowOk ((64,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue64_2_5

theorem firstPortKey64_2_5 : decide (((64,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey64_2_5

theorem firstPortValue64_2_6 : firstRowOk ((64,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue64_2_6

theorem firstPortKey64_2_6 : decide (((64,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey64_2_6

theorem firstPortValue64_2_7 : firstRowOk ((64,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue64_2_7

theorem firstPortKey64_2_7 : decide (((64,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey64_2_7

theorem firstPortValues64Part2 : firstR64Part2.all firstRowOk = true := by
  simp only [firstR64Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_2_0, firstPortValue64_2_1, firstPortValue64_2_2, firstPortValue64_2_3, firstPortValue64_2_4, firstPortValue64_2_5, firstPortValue64_2_6, firstPortValue64_2_7]
#print axioms firstPortValues64Part2

theorem firstPortKeys64Part2 : firstR64Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_2_0, firstPortKey64_2_1, firstPortKey64_2_2, firstPortKey64_2_3, firstPortKey64_2_4, firstPortKey64_2_5, firstPortKey64_2_6, firstPortKey64_2_7, True.intro⟩
#print axioms firstPortKeys64Part2

theorem firstPortValue64_3_0 : firstRowOk ((64,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue64_3_0

theorem firstPortKey64_3_0 : decide (((64,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey64_3_0

theorem firstPortValue64_3_1 : firstRowOk ((64,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue64_3_1

theorem firstPortKey64_3_1 : decide (((64,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey64_3_1

theorem firstPortValue64_3_2 : firstRowOk ((64,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue64_3_2

theorem firstPortKey64_3_2 : decide (((64,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey64_3_2

theorem firstPortValue64_3_3 : firstRowOk ((64,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue64_3_3

theorem firstPortKey64_3_3 : decide (((64,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey64_3_3

theorem firstPortValues64Part3 : firstR64Part3.all firstRowOk = true := by
  simp only [firstR64Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_3_0, firstPortValue64_3_1, firstPortValue64_3_2, firstPortValue64_3_3]
#print axioms firstPortValues64Part3

theorem firstPortKeys64Part3 : firstR64Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_3_0, firstPortKey64_3_1, firstPortKey64_3_2, firstPortKey64_3_3, True.intro⟩
#print axioms firstPortKeys64Part3

theorem firstPortValues64 : firstR64.all firstRowOk = true := by
  simp only [firstR64, List.all_append, Bool.true_and, firstPortValues64Part0, firstPortValues64Part1, firstPortValues64Part2, firstPortValues64Part3]
#print axioms firstPortValues64

theorem firstPortKeys64 : firstR64.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64, List.all_append, Bool.true_and, firstPortKeys64Part0, firstPortKeys64Part1, firstPortKeys64Part2, firstPortKeys64Part3]
#print axioms firstPortKeys64

end Conjectures.Erdos.P931.FourThree
