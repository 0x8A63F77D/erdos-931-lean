module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue81_0_0 : firstRowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue81_0_0

theorem firstPortKey81_0_0 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey81_0_0

theorem firstPortValue81_0_1 : firstRowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue81_0_1

theorem firstPortKey81_0_1 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey81_0_1

theorem firstPortValue81_0_2 : firstRowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue81_0_2

theorem firstPortKey81_0_2 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey81_0_2

theorem firstPortValue81_0_3 : firstRowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue81_0_3

theorem firstPortKey81_0_3 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey81_0_3

theorem firstPortValue81_0_4 : firstRowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue81_0_4

theorem firstPortKey81_0_4 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey81_0_4

theorem firstPortValue81_0_5 : firstRowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue81_0_5

theorem firstPortKey81_0_5 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey81_0_5

theorem firstPortValue81_0_6 : firstRowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue81_0_6

theorem firstPortKey81_0_6 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey81_0_6

theorem firstPortValue81_0_7 : firstRowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue81_0_7

theorem firstPortKey81_0_7 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey81_0_7

theorem firstPortValues81Part0 : firstR81Part0.all firstRowOk = true := by
  simp only [firstR81Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue81_0_0, firstPortValue81_0_1, firstPortValue81_0_2, firstPortValue81_0_3, firstPortValue81_0_4, firstPortValue81_0_5, firstPortValue81_0_6, firstPortValue81_0_7]
#print axioms firstPortValues81Part0

theorem firstPortKeys81Part0 : firstR81Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR81Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey81_0_0, firstPortKey81_0_1, firstPortKey81_0_2, firstPortKey81_0_3, firstPortKey81_0_4, firstPortKey81_0_5, firstPortKey81_0_6, firstPortKey81_0_7, True.intro⟩
#print axioms firstPortKeys81Part0

theorem firstPortValue81_1_0 : firstRowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue81_1_0

theorem firstPortKey81_1_0 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey81_1_0

theorem firstPortValue81_1_1 : firstRowOk ((81,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue81_1_1

theorem firstPortKey81_1_1 : decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey81_1_1

theorem firstPortValues81Part1 : firstR81Part1.all firstRowOk = true := by
  simp only [firstR81Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue81_1_0, firstPortValue81_1_1]
#print axioms firstPortValues81Part1

theorem firstPortKeys81Part1 : firstR81Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR81Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey81_1_0, firstPortKey81_1_1, True.intro⟩
#print axioms firstPortKeys81Part1

theorem firstPortValues81 : firstR81.all firstRowOk = true := by
  simp only [firstR81, List.all_append, Bool.true_and, firstPortValues81Part0, firstPortValues81Part1]
#print axioms firstPortValues81

theorem firstPortKeys81 : firstR81.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR81, List.all_append, Bool.true_and, firstPortKeys81Part0, firstPortKeys81Part1]
#print axioms firstPortKeys81

end Conjectures.Erdos.P931.FourThree
