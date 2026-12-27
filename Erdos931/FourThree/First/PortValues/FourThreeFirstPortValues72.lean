module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue72_0_0 : firstRowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue72_0_0

theorem firstPortKey72_0_0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey72_0_0

theorem firstPortValue72_0_1 : firstRowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue72_0_1

theorem firstPortKey72_0_1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey72_0_1

theorem firstPortValue72_0_2 : firstRowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue72_0_2

theorem firstPortKey72_0_2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey72_0_2

theorem firstPortValue72_0_3 : firstRowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue72_0_3

theorem firstPortKey72_0_3 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey72_0_3

theorem firstPortValue72_0_4 : firstRowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue72_0_4

theorem firstPortKey72_0_4 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey72_0_4

theorem firstPortValue72_0_5 : firstRowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue72_0_5

theorem firstPortKey72_0_5 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey72_0_5

theorem firstPortValue72_0_6 : firstRowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue72_0_6

theorem firstPortKey72_0_6 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey72_0_6

theorem firstPortValue72_0_7 : firstRowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry159.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue72_0_7

theorem firstPortKey72_0_7 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey72_0_7

theorem firstPortValues72Part0 : firstR72Part0.all firstRowOk = true := by
  simp only [firstR72Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue72_0_0, firstPortValue72_0_1, firstPortValue72_0_2, firstPortValue72_0_3, firstPortValue72_0_4, firstPortValue72_0_5, firstPortValue72_0_6, firstPortValue72_0_7]
#print axioms firstPortValues72Part0

theorem firstPortKeys72Part0 : firstR72Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR72Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey72_0_0, firstPortKey72_0_1, firstPortKey72_0_2, firstPortKey72_0_3, firstPortKey72_0_4, firstPortKey72_0_5, firstPortKey72_0_6, firstPortKey72_0_7, True.intro⟩
#print axioms firstPortKeys72Part0

theorem firstPortValue72_1_0 : firstRowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue72_1_0

theorem firstPortKey72_1_0 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey72_1_0

theorem firstPortValue72_1_1 : firstRowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry160.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue72_1_1

theorem firstPortKey72_1_1 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey72_1_1

theorem firstPortValue72_1_2 : firstRowOk ((72,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry158.1)
    (firstLookupBlock firstBlockCache 72) = 0) = true
  rw [firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue72_1_2

theorem firstPortKey72_1_2 : decide (((72,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey72_1_2

theorem firstPortValues72Part1 : firstR72Part1.all firstRowOk = true := by
  simp only [firstR72Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue72_1_0, firstPortValue72_1_1, firstPortValue72_1_2]
#print axioms firstPortValues72Part1

theorem firstPortKeys72Part1 : firstR72Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR72Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey72_1_0, firstPortKey72_1_1, firstPortKey72_1_2, True.intro⟩
#print axioms firstPortKeys72Part1

theorem firstPortValues72 : firstR72.all firstRowOk = true := by
  simp only [firstR72, List.all_append, Bool.true_and, firstPortValues72Part0, firstPortValues72Part1]
#print axioms firstPortValues72

theorem firstPortKeys72 : firstR72.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR72, List.all_append, Bool.true_and, firstPortKeys72Part0, firstPortKeys72Part1]
#print axioms firstPortKeys72

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue73_0_0 : firstRowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : FirstRowKey) = firstBEntry110.1 from rfl, firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue73_0_0

theorem firstPortKey73_0_0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey73_0_0

theorem firstPortValue73_0_1 : firstRowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue73_0_1

theorem firstPortKey73_0_1 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey73_0_1

theorem firstPortValue73_0_2 : firstRowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue73_0_2

theorem firstPortKey73_0_2 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey73_0_2

theorem firstPortValue73_0_3 : firstRowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue73_0_3

theorem firstPortKey73_0_3 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey73_0_3

theorem firstPortValue73_0_4 : firstRowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue73_0_4

theorem firstPortKey73_0_4 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey73_0_4

theorem firstPortValue73_0_5 : firstRowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue73_0_5

theorem firstPortKey73_0_5 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey73_0_5

theorem firstPortValue73_0_6 : firstRowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue73_0_6

theorem firstPortKey73_0_6 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey73_0_6

theorem firstPortValue73_0_7 : firstRowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue73_0_7

theorem firstPortKey73_0_7 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey73_0_7

theorem firstPortValues73Part0 : firstR73Part0.all firstRowOk = true := by
  simp only [firstR73Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue73_0_0, firstPortValue73_0_1, firstPortValue73_0_2, firstPortValue73_0_3, firstPortValue73_0_4, firstPortValue73_0_5, firstPortValue73_0_6, firstPortValue73_0_7]
#print axioms firstPortValues73Part0

theorem firstPortKeys73Part0 : firstR73Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey73_0_0, firstPortKey73_0_1, firstPortKey73_0_2, firstPortKey73_0_3, firstPortKey73_0_4, firstPortKey73_0_5, firstPortKey73_0_6, firstPortKey73_0_7, True.intro⟩
#print axioms firstPortKeys73Part0

theorem firstPortValue73_1_0 : firstRowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue73_1_0

theorem firstPortKey73_1_0 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey73_1_0

theorem firstPortValue73_1_1 : firstRowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue73_1_1

theorem firstPortKey73_1_1 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey73_1_1

theorem firstPortValue73_1_2 : firstRowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue73_1_2

theorem firstPortKey73_1_2 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey73_1_2

theorem firstPortValue73_1_3 : firstRowOk ((73,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue73_1_3

theorem firstPortKey73_1_3 : decide (((73,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey73_1_3

theorem firstPortValues73Part1 : firstR73Part1.all firstRowOk = true := by
  simp only [firstR73Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue73_1_0, firstPortValue73_1_1, firstPortValue73_1_2, firstPortValue73_1_3]
#print axioms firstPortValues73Part1

theorem firstPortKeys73Part1 : firstR73Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey73_1_0, firstPortKey73_1_1, firstPortKey73_1_2, firstPortKey73_1_3, True.intro⟩
#print axioms firstPortKeys73Part1

theorem firstPortValues73 : firstR73.all firstRowOk = true := by
  simp only [firstR73, List.all_append, Bool.true_and, firstPortValues73Part0, firstPortValues73Part1]
#print axioms firstPortValues73

theorem firstPortKeys73 : firstR73.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73, List.all_append, Bool.true_and, firstPortKeys73Part0, firstPortKeys73Part1]
#print axioms firstPortKeys73

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue74_0_0 : firstRowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue74_0_0

theorem firstPortKey74_0_0 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey74_0_0

theorem firstPortValue74_0_1 : firstRowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue74_0_1

theorem firstPortKey74_0_1 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey74_0_1

theorem firstPortValue74_0_2 : firstRowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue74_0_2

theorem firstPortKey74_0_2 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey74_0_2

theorem firstPortValue74_0_3 : firstRowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue74_0_3

theorem firstPortKey74_0_3 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey74_0_3

theorem firstPortValue74_0_4 : firstRowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue74_0_4

theorem firstPortKey74_0_4 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey74_0_4

theorem firstPortValue74_0_5 : firstRowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue74_0_5

theorem firstPortKey74_0_5 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey74_0_5

theorem firstPortValue74_0_6 : firstRowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue74_0_6

theorem firstPortKey74_0_6 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey74_0_6

theorem firstPortValue74_0_7 : firstRowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue74_0_7

theorem firstPortKey74_0_7 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey74_0_7

theorem firstPortValues74Part0 : firstR74Part0.all firstRowOk = true := by
  simp only [firstR74Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue74_0_0, firstPortValue74_0_1, firstPortValue74_0_2, firstPortValue74_0_3, firstPortValue74_0_4, firstPortValue74_0_5, firstPortValue74_0_6, firstPortValue74_0_7]
#print axioms firstPortValues74Part0

theorem firstPortKeys74Part0 : firstR74Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR74Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey74_0_0, firstPortKey74_0_1, firstPortKey74_0_2, firstPortKey74_0_3, firstPortKey74_0_4, firstPortKey74_0_5, firstPortKey74_0_6, firstPortKey74_0_7, True.intro⟩
#print axioms firstPortKeys74Part0

theorem firstPortValue74_1_0 : firstRowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue74_1_0

theorem firstPortKey74_1_0 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey74_1_0

theorem firstPortValue74_1_1 : firstRowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue74_1_1

theorem firstPortKey74_1_1 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey74_1_1

theorem firstPortValue74_1_2 : firstRowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue74_1_2

theorem firstPortKey74_1_2 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey74_1_2

theorem firstPortValue74_1_3 : firstRowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue74_1_3

theorem firstPortKey74_1_3 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey74_1_3

theorem firstPortValue74_1_4 : firstRowOk ((74,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue74_1_4

theorem firstPortKey74_1_4 : decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey74_1_4

theorem firstPortValue74_1_5 : firstRowOk ((74,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue74_1_5

theorem firstPortKey74_1_5 : decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey74_1_5

theorem firstPortValue74_1_6 : firstRowOk ((74,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue74_1_6

theorem firstPortKey74_1_6 : decide (((74,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey74_1_6

theorem firstPortValue74_1_7 : firstRowOk ((74,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue74_1_7

theorem firstPortKey74_1_7 : decide (((74,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey74_1_7

theorem firstPortValues74Part1 : firstR74Part1.all firstRowOk = true := by
  simp only [firstR74Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue74_1_0, firstPortValue74_1_1, firstPortValue74_1_2, firstPortValue74_1_3, firstPortValue74_1_4, firstPortValue74_1_5, firstPortValue74_1_6, firstPortValue74_1_7]
#print axioms firstPortValues74Part1

theorem firstPortKeys74Part1 : firstR74Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR74Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey74_1_0, firstPortKey74_1_1, firstPortKey74_1_2, firstPortKey74_1_3, firstPortKey74_1_4, firstPortKey74_1_5, firstPortKey74_1_6, firstPortKey74_1_7, True.intro⟩
#print axioms firstPortKeys74Part1

theorem firstPortValues74 : firstR74.all firstRowOk = true := by
  simp only [firstR74, List.all_append, Bool.true_and, firstPortValues74Part0, firstPortValues74Part1]
#print axioms firstPortValues74

theorem firstPortKeys74 : firstR74.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR74, List.all_append, Bool.true_and, firstPortKeys74Part0, firstPortKeys74Part1]
#print axioms firstPortKeys74

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue75_0_0 : firstRowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue75_0_0

theorem firstPortKey75_0_0 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey75_0_0

theorem firstPortValue75_0_1 : firstRowOk ((75,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue75_0_1

theorem firstPortKey75_0_1 : decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey75_0_1

theorem firstPortValue75_0_2 : firstRowOk ((75,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue75_0_2

theorem firstPortKey75_0_2 : decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey75_0_2

theorem firstPortValue75_0_3 : firstRowOk ((75,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue75_0_3

theorem firstPortKey75_0_3 : decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey75_0_3

theorem firstPortValue75_0_4 : firstRowOk ((75,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue75_0_4

theorem firstPortKey75_0_4 : decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey75_0_4

theorem firstPortValue75_0_5 : firstRowOk ((75,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue75_0_5

theorem firstPortKey75_0_5 : decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey75_0_5

theorem firstPortValue75_0_6 : firstRowOk ((75,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : FirstRowKey) = firstBEntry174.1 from rfl, firstPortBLookup174]
  decide +kernel
#print axioms firstPortValue75_0_6

theorem firstPortKey75_0_6 : decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey75_0_6

theorem firstPortValue75_0_7 : firstRowOk ((75,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue75_0_7

theorem firstPortKey75_0_7 : decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey75_0_7

theorem firstPortValues75Part0 : firstR75Part0.all firstRowOk = true := by
  simp only [firstR75Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_0_0, firstPortValue75_0_1, firstPortValue75_0_2, firstPortValue75_0_3, firstPortValue75_0_4, firstPortValue75_0_5, firstPortValue75_0_6, firstPortValue75_0_7]
#print axioms firstPortValues75Part0

theorem firstPortKeys75Part0 : firstR75Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_0_0, firstPortKey75_0_1, firstPortKey75_0_2, firstPortKey75_0_3, firstPortKey75_0_4, firstPortKey75_0_5, firstPortKey75_0_6, firstPortKey75_0_7, True.intro⟩
#print axioms firstPortKeys75Part0

theorem firstPortValue75_1_0 : firstRowOk ((75,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue75_1_0

theorem firstPortKey75_1_0 : decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey75_1_0

theorem firstPortValue75_1_1 : firstRowOk ((75,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue75_1_1

theorem firstPortKey75_1_1 : decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey75_1_1

theorem firstPortValue75_1_2 : firstRowOk ((75,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue75_1_2

theorem firstPortKey75_1_2 : decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey75_1_2

theorem firstPortValue75_1_3 : firstRowOk ((75,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : FirstRowKey) = firstBEntry175.1 from rfl, firstPortBLookup175]
  decide +kernel
#print axioms firstPortValue75_1_3

theorem firstPortKey75_1_3 : decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey75_1_3

theorem firstPortValue75_1_4 : firstRowOk ((75,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue75_1_4

theorem firstPortKey75_1_4 : decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey75_1_4

theorem firstPortValue75_1_5 : firstRowOk ((75,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue75_1_5

theorem firstPortKey75_1_5 : decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey75_1_5

theorem firstPortValue75_1_6 : firstRowOk ((75,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : FirstRowKey) = firstBEntry176.1 from rfl, firstPortBLookup176]
  decide +kernel
#print axioms firstPortValue75_1_6

theorem firstPortKey75_1_6 : decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey75_1_6

theorem firstPortValue75_1_7 : firstRowOk ((75,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : FirstRowKey) = firstBEntry177.1 from rfl, firstPortBLookup177]
  decide +kernel
#print axioms firstPortValue75_1_7

theorem firstPortKey75_1_7 : decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey75_1_7

theorem firstPortValues75Part1 : firstR75Part1.all firstRowOk = true := by
  simp only [firstR75Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_1_0, firstPortValue75_1_1, firstPortValue75_1_2, firstPortValue75_1_3, firstPortValue75_1_4, firstPortValue75_1_5, firstPortValue75_1_6, firstPortValue75_1_7]
#print axioms firstPortValues75Part1

theorem firstPortKeys75Part1 : firstR75Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_1_0, firstPortKey75_1_1, firstPortKey75_1_2, firstPortKey75_1_3, firstPortKey75_1_4, firstPortKey75_1_5, firstPortKey75_1_6, firstPortKey75_1_7, True.intro⟩
#print axioms firstPortKeys75Part1

theorem firstPortValue75_2_0 : firstRowOk ((75,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue75_2_0

theorem firstPortKey75_2_0 : decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey75_2_0

theorem firstPortValue75_2_1 : firstRowOk ((75,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : FirstRowKey) = firstBEntry189.1 from rfl, firstPortBLookup189]
  decide +kernel
#print axioms firstPortValue75_2_1

theorem firstPortKey75_2_1 : decide (((75,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey75_2_1

theorem firstPortValue75_2_2 : firstRowOk ((75,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue75_2_2

theorem firstPortKey75_2_2 : decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey75_2_2

theorem firstPortValue75_2_3 : firstRowOk ((75,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue75_2_3

theorem firstPortKey75_2_3 : decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey75_2_3

theorem firstPortValue75_2_4 : firstRowOk ((75,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue75_2_4

theorem firstPortKey75_2_4 : decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey75_2_4

theorem firstPortValue75_2_5 : firstRowOk ((75,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : FirstRowKey) = firstBEntry171.1 from rfl, firstPortBLookup171]
  decide +kernel
#print axioms firstPortValue75_2_5

theorem firstPortKey75_2_5 : decide (((75,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey75_2_5

theorem firstPortValue75_2_6 : firstRowOk ((75,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue75_2_6

theorem firstPortKey75_2_6 : decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey75_2_6

theorem firstPortValue75_2_7 : firstRowOk ((75,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : FirstRowKey) = firstBEntry172.1 from rfl, firstPortBLookup172]
  decide +kernel
#print axioms firstPortValue75_2_7

theorem firstPortKey75_2_7 : decide (((75,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey75_2_7

theorem firstPortValues75Part2 : firstR75Part2.all firstRowOk = true := by
  simp only [firstR75Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_2_0, firstPortValue75_2_1, firstPortValue75_2_2, firstPortValue75_2_3, firstPortValue75_2_4, firstPortValue75_2_5, firstPortValue75_2_6, firstPortValue75_2_7]
#print axioms firstPortValues75Part2

theorem firstPortKeys75Part2 : firstR75Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_2_0, firstPortKey75_2_1, firstPortKey75_2_2, firstPortKey75_2_3, firstPortKey75_2_4, firstPortKey75_2_5, firstPortKey75_2_6, firstPortKey75_2_7, True.intro⟩
#print axioms firstPortKeys75Part2

theorem firstPortValue75_3_0 : firstRowOk ((75,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : FirstRowKey) = firstBEntry167.1 from rfl, firstPortBLookup167]
  decide +kernel
#print axioms firstPortValue75_3_0

theorem firstPortKey75_3_0 : decide (((75,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey75_3_0

theorem firstPortValues75Part3 : firstR75Part3.all firstRowOk = true := by
  simp only [firstR75Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_3_0]
#print axioms firstPortValues75Part3

theorem firstPortKeys75Part3 : firstR75Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_3_0, True.intro⟩
#print axioms firstPortKeys75Part3

theorem firstPortValues75 : firstR75.all firstRowOk = true := by
  simp only [firstR75, List.all_append, Bool.true_and, firstPortValues75Part0, firstPortValues75Part1, firstPortValues75Part2, firstPortValues75Part3]
#print axioms firstPortValues75

theorem firstPortKeys75 : firstR75.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75, List.all_append, Bool.true_and, firstPortKeys75Part0, firstPortKeys75Part1, firstPortKeys75Part2, firstPortKeys75Part3]
#print axioms firstPortKeys75

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue76_0_0 : firstRowOk ((76,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue76_0_0

theorem firstPortKey76_0_0 : decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey76_0_0

theorem firstPortValue76_0_1 : firstRowOk ((76,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue76_0_1

theorem firstPortKey76_0_1 : decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey76_0_1

theorem firstPortValue76_0_2 : firstRowOk ((76,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue76_0_2

theorem firstPortKey76_0_2 : decide (((76,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey76_0_2

theorem firstPortValue76_0_3 : firstRowOk ((76,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue76_0_3

theorem firstPortKey76_0_3 : decide (((76,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey76_0_3

theorem firstPortValue76_0_4 : firstRowOk ((76,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue76_0_4

theorem firstPortKey76_0_4 : decide (((76,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey76_0_4

theorem firstPortValue76_0_5 : firstRowOk ((76,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue76_0_5

theorem firstPortKey76_0_5 : decide (((76,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey76_0_5

theorem firstPortValue76_0_6 : firstRowOk ((76,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : FirstRowKey) = firstBEntry174.1 from rfl, firstPortBLookup174]
  decide +kernel
#print axioms firstPortValue76_0_6

theorem firstPortKey76_0_6 : decide (((76,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey76_0_6

theorem firstPortValue76_0_7 : firstRowOk ((76,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : FirstRowKey) = firstBEntry185.1 from rfl, firstPortBLookup185]
  decide +kernel
#print axioms firstPortValue76_0_7

theorem firstPortKey76_0_7 : decide (((76,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem185)
#print axioms firstPortKey76_0_7

theorem firstPortValues76Part0 : firstR76Part0.all firstRowOk = true := by
  simp only [firstR76Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_0_0, firstPortValue76_0_1, firstPortValue76_0_2, firstPortValue76_0_3, firstPortValue76_0_4, firstPortValue76_0_5, firstPortValue76_0_6, firstPortValue76_0_7]
#print axioms firstPortValues76Part0

theorem firstPortKeys76Part0 : firstR76Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_0_0, firstPortKey76_0_1, firstPortKey76_0_2, firstPortKey76_0_3, firstPortKey76_0_4, firstPortKey76_0_5, firstPortKey76_0_6, firstPortKey76_0_7, True.intro⟩
#print axioms firstPortKeys76Part0

theorem firstPortValue76_1_0 : firstRowOk ((76,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue76_1_0

theorem firstPortKey76_1_0 : decide (((76,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey76_1_0

theorem firstPortValue76_1_1 : firstRowOk ((76,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue76_1_1

theorem firstPortKey76_1_1 : decide (((76,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey76_1_1

theorem firstPortValue76_1_2 : firstRowOk ((76,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue76_1_2

theorem firstPortKey76_1_2 : decide (((76,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey76_1_2

theorem firstPortValue76_1_3 : firstRowOk ((76,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue76_1_3

theorem firstPortKey76_1_3 : decide (((76,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey76_1_3

theorem firstPortValue76_1_4 : firstRowOk ((76,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : FirstRowKey) = firstBEntry175.1 from rfl, firstPortBLookup175]
  decide +kernel
#print axioms firstPortValue76_1_4

theorem firstPortKey76_1_4 : decide (((76,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey76_1_4

theorem firstPortValue76_1_5 : firstRowOk ((76,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : FirstRowKey) = firstBEntry186.1 from rfl, firstPortBLookup186]
  decide +kernel
#print axioms firstPortValue76_1_5

theorem firstPortKey76_1_5 : decide (((76,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem186)
#print axioms firstPortKey76_1_5

theorem firstPortValue76_1_6 : firstRowOk ((76,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue76_1_6

theorem firstPortKey76_1_6 : decide (((76,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey76_1_6

theorem firstPortValue76_1_7 : firstRowOk ((76,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue76_1_7

theorem firstPortKey76_1_7 : decide (((76,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey76_1_7

theorem firstPortValues76Part1 : firstR76Part1.all firstRowOk = true := by
  simp only [firstR76Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_1_0, firstPortValue76_1_1, firstPortValue76_1_2, firstPortValue76_1_3, firstPortValue76_1_4, firstPortValue76_1_5, firstPortValue76_1_6, firstPortValue76_1_7]
#print axioms firstPortValues76Part1

theorem firstPortKeys76Part1 : firstR76Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_1_0, firstPortKey76_1_1, firstPortKey76_1_2, firstPortKey76_1_3, firstPortKey76_1_4, firstPortKey76_1_5, firstPortKey76_1_6, firstPortKey76_1_7, True.intro⟩
#print axioms firstPortKeys76Part1

theorem firstPortValue76_2_0 : firstRowOk ((76,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : FirstRowKey) = firstBEntry176.1 from rfl, firstPortBLookup176]
  decide +kernel
#print axioms firstPortValue76_2_0

theorem firstPortKey76_2_0 : decide (((76,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey76_2_0

theorem firstPortValue76_2_1 : firstRowOk ((76,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : FirstRowKey) = firstBEntry187.1 from rfl, firstPortBLookup187]
  decide +kernel
#print axioms firstPortValue76_2_1

theorem firstPortKey76_2_1 : decide (((76,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem187)
#print axioms firstPortKey76_2_1

theorem firstPortValue76_2_2 : firstRowOk ((76,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : FirstRowKey) = firstBEntry177.1 from rfl, firstPortBLookup177]
  decide +kernel
#print axioms firstPortValue76_2_2

theorem firstPortKey76_2_2 : decide (((76,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey76_2_2

theorem firstPortValue76_2_3 : firstRowOk ((76,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : FirstRowKey) = firstBEntry188.1 from rfl, firstPortBLookup188]
  decide +kernel
#print axioms firstPortValue76_2_3

theorem firstPortKey76_2_3 : decide (((76,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem188)
#print axioms firstPortKey76_2_3

theorem firstPortValue76_2_4 : firstRowOk ((76,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue76_2_4

theorem firstPortKey76_2_4 : decide (((76,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey76_2_4

theorem firstPortValue76_2_5 : firstRowOk ((76,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : FirstRowKey) = firstBEntry189.1 from rfl, firstPortBLookup189]
  decide +kernel
#print axioms firstPortValue76_2_5

theorem firstPortKey76_2_5 : decide (((76,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey76_2_5

theorem firstPortValue76_2_6 : firstRowOk ((76,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : FirstRowKey) = firstBEntry190.1 from rfl, firstPortBLookup190]
  decide +kernel
#print axioms firstPortValue76_2_6

theorem firstPortKey76_2_6 : decide (((76,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey76_2_6

theorem firstPortValue76_2_7 : firstRowOk ((76,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,3,0⟩ : FirstRowKey) = firstBEntry203.1 from rfl, firstPortBLookup203]
  decide +kernel
#print axioms firstPortValue76_2_7

theorem firstPortKey76_2_7 : decide (((76,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem203)
#print axioms firstPortKey76_2_7

theorem firstPortValues76Part2 : firstR76Part2.all firstRowOk = true := by
  simp only [firstR76Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_2_0, firstPortValue76_2_1, firstPortValue76_2_2, firstPortValue76_2_3, firstPortValue76_2_4, firstPortValue76_2_5, firstPortValue76_2_6, firstPortValue76_2_7]
#print axioms firstPortValues76Part2

theorem firstPortKeys76Part2 : firstR76Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_2_0, firstPortKey76_2_1, firstPortKey76_2_2, firstPortKey76_2_3, firstPortKey76_2_4, firstPortKey76_2_5, firstPortKey76_2_6, firstPortKey76_2_7, True.intro⟩
#print axioms firstPortKeys76Part2

theorem firstPortValue76_3_0 : firstRowOk ((76,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : FirstRowKey) = firstBEntry191.1 from rfl, firstPortBLookup191]
  decide +kernel
#print axioms firstPortValue76_3_0

theorem firstPortKey76_3_0 : decide (((76,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey76_3_0

theorem firstPortValue76_3_1 : firstRowOk ((76,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,1⟩ : FirstRowKey) = firstBEntry205.1 from rfl, firstPortBLookup205]
  decide +kernel
#print axioms firstPortValue76_3_1

theorem firstPortKey76_3_1 : decide (((76,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem205)
#print axioms firstPortKey76_3_1

theorem firstPortValue76_3_2 : firstRowOk ((76,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue76_3_2

theorem firstPortKey76_3_2 : decide (((76,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey76_3_2

theorem firstPortValue76_3_3 : firstRowOk ((76,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue76_3_3

theorem firstPortKey76_3_3 : decide (((76,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey76_3_3

theorem firstPortValue76_3_4 : firstRowOk ((76,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue76_3_4

theorem firstPortKey76_3_4 : decide (((76,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey76_3_4

theorem firstPortValue76_3_5 : firstRowOk ((76,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : FirstRowKey) = firstBEntry171.1 from rfl, firstPortBLookup171]
  decide +kernel
#print axioms firstPortValue76_3_5

theorem firstPortKey76_3_5 : decide (((76,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey76_3_5

theorem firstPortValue76_3_6 : firstRowOk ((76,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,0⟩ : FirstRowKey) = firstBEntry179.1 from rfl, firstPortBLookup179]
  decide +kernel
#print axioms firstPortValue76_3_6

theorem firstPortKey76_3_6 : decide (((76,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey76_3_6

theorem firstPortValue76_3_7 : firstRowOk ((76,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue76_3_7

theorem firstPortKey76_3_7 : decide (((76,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey76_3_7

theorem firstPortValues76Part3 : firstR76Part3.all firstRowOk = true := by
  simp only [firstR76Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_3_0, firstPortValue76_3_1, firstPortValue76_3_2, firstPortValue76_3_3, firstPortValue76_3_4, firstPortValue76_3_5, firstPortValue76_3_6, firstPortValue76_3_7]
#print axioms firstPortValues76Part3

theorem firstPortKeys76Part3 : firstR76Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_3_0, firstPortKey76_3_1, firstPortKey76_3_2, firstPortKey76_3_3, firstPortKey76_3_4, firstPortKey76_3_5, firstPortKey76_3_6, firstPortKey76_3_7, True.intro⟩
#print axioms firstPortKeys76Part3

theorem firstPortValue76_4_0 : firstRowOk ((76,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : FirstRowKey) = firstBEntry172.1 from rfl, firstPortBLookup172]
  decide +kernel
#print axioms firstPortValue76_4_0

theorem firstPortKey76_4_0 : decide (((76,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey76_4_0

theorem firstPortValue76_4_1 : firstRowOk ((76,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,1⟩ : FirstRowKey) = firstBEntry180.1 from rfl, firstPortBLookup180]
  decide +kernel
#print axioms firstPortValue76_4_1

theorem firstPortKey76_4_1 : decide (((76,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey76_4_1

theorem firstPortValue76_4_2 : firstRowOk ((76,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,2⟩ : FirstRowKey) = firstBEntry181.1 from rfl, firstPortBLookup181]
  decide +kernel
#print axioms firstPortValue76_4_2

theorem firstPortKey76_4_2 : decide (((76,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey76_4_2

theorem firstPortValue76_4_3 : firstRowOk ((76,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : FirstRowKey) = firstBEntry167.1 from rfl, firstPortBLookup167]
  decide +kernel
#print axioms firstPortValue76_4_3

theorem firstPortKey76_4_3 : decide (((76,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey76_4_3

theorem firstPortValue76_4_4 : firstRowOk ((76,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,0⟩ : FirstRowKey) = firstBEntry173.1 from rfl, firstPortBLookup173]
  decide +kernel
#print axioms firstPortValue76_4_4

theorem firstPortKey76_4_4 : decide (((76,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey76_4_4

theorem firstPortValues76Part4 : firstR76Part4.all firstRowOk = true := by
  simp only [firstR76Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_4_0, firstPortValue76_4_1, firstPortValue76_4_2, firstPortValue76_4_3, firstPortValue76_4_4]
#print axioms firstPortValues76Part4

theorem firstPortKeys76Part4 : firstR76Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_4_0, firstPortKey76_4_1, firstPortKey76_4_2, firstPortKey76_4_3, firstPortKey76_4_4, True.intro⟩
#print axioms firstPortKeys76Part4

theorem firstPortValues76 : firstR76.all firstRowOk = true := by
  simp only [firstR76, List.all_append, Bool.true_and, firstPortValues76Part0, firstPortValues76Part1, firstPortValues76Part2, firstPortValues76Part3, firstPortValues76Part4]
#print axioms firstPortValues76

theorem firstPortKeys76 : firstR76.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76, List.all_append, Bool.true_and, firstPortKeys76Part0, firstPortKeys76Part1, firstPortKeys76Part2, firstPortKeys76Part3, firstPortKeys76Part4]
#print axioms firstPortKeys76

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue77_0_0 : firstRowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue77_0_0

theorem firstPortKey77_0_0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey77_0_0

theorem firstPortValue77_0_1 : firstRowOk ((77,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue77_0_1

theorem firstPortKey77_0_1 : decide (((77,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey77_0_1

theorem firstPortValue77_0_2 : firstRowOk ((77,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue77_0_2

theorem firstPortKey77_0_2 : decide (((77,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey77_0_2

theorem firstPortValue77_0_3 : firstRowOk ((77,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue77_0_3

theorem firstPortKey77_0_3 : decide (((77,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey77_0_3

theorem firstPortValue77_0_4 : firstRowOk ((77,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue77_0_4

theorem firstPortKey77_0_4 : decide (((77,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey77_0_4

theorem firstPortValue77_0_5 : firstRowOk ((77,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry115.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup115]
  decide +kernel
#print axioms firstPortValue77_0_5

theorem firstPortKey77_0_5 : decide (((77,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey77_0_5

theorem firstPortValue77_0_6 : firstRowOk ((77,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue77_0_6

theorem firstPortKey77_0_6 : decide (((77,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey77_0_6

theorem firstPortValue77_0_7 : firstRowOk ((77,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue77_0_7

theorem firstPortKey77_0_7 : decide (((77,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey77_0_7

theorem firstPortValues77Part0 : firstR77Part0.all firstRowOk = true := by
  simp only [firstR77Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue77_0_0, firstPortValue77_0_1, firstPortValue77_0_2, firstPortValue77_0_3, firstPortValue77_0_4, firstPortValue77_0_5, firstPortValue77_0_6, firstPortValue77_0_7]
#print axioms firstPortValues77Part0

theorem firstPortKeys77Part0 : firstR77Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey77_0_0, firstPortKey77_0_1, firstPortKey77_0_2, firstPortKey77_0_3, firstPortKey77_0_4, firstPortKey77_0_5, firstPortKey77_0_6, firstPortKey77_0_7, True.intro⟩
#print axioms firstPortKeys77Part0

theorem firstPortValue77_1_0 : firstRowOk ((77,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue77_1_0

theorem firstPortKey77_1_0 : decide (((77,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey77_1_0

theorem firstPortValue77_1_1 : firstRowOk ((77,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry121.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup121]
  decide +kernel
#print axioms firstPortValue77_1_1

theorem firstPortKey77_1_1 : decide (((77,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey77_1_1

theorem firstPortValue77_1_2 : firstRowOk ((77,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue77_1_2

theorem firstPortKey77_1_2 : decide (((77,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey77_1_2

theorem firstPortValue77_1_3 : firstRowOk ((77,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry125.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup125]
  decide +kernel
#print axioms firstPortValue77_1_3

theorem firstPortKey77_1_3 : decide (((77,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey77_1_3

theorem firstPortValue77_1_4 : firstRowOk ((77,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry130.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup130]
  decide +kernel
#print axioms firstPortValue77_1_4

theorem firstPortKey77_1_4 : decide (((77,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey77_1_4

theorem firstPortValue77_1_5 : firstRowOk ((77,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry134.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue77_1_5

theorem firstPortKey77_1_5 : decide (((77,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey77_1_5

theorem firstPortValue77_1_6 : firstRowOk ((77,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry135.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue77_1_6

theorem firstPortKey77_1_6 : decide (((77,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey77_1_6

theorem firstPortValue77_1_7 : firstRowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue77_1_7

theorem firstPortKey77_1_7 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey77_1_7

theorem firstPortValues77Part1 : firstR77Part1.all firstRowOk = true := by
  simp only [firstR77Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue77_1_0, firstPortValue77_1_1, firstPortValue77_1_2, firstPortValue77_1_3, firstPortValue77_1_4, firstPortValue77_1_5, firstPortValue77_1_6, firstPortValue77_1_7]
#print axioms firstPortValues77Part1

theorem firstPortKeys77Part1 : firstR77Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey77_1_0, firstPortKey77_1_1, firstPortKey77_1_2, firstPortKey77_1_3, firstPortKey77_1_4, firstPortKey77_1_5, firstPortKey77_1_6, firstPortKey77_1_7, True.intro⟩
#print axioms firstPortKeys77Part1

theorem firstPortValues77 : firstR77.all firstRowOk = true := by
  simp only [firstR77, List.all_append, Bool.true_and, firstPortValues77Part0, firstPortValues77Part1]
#print axioms firstPortValues77

theorem firstPortKeys77 : firstR77.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77, List.all_append, Bool.true_and, firstPortKeys77Part0, firstPortKeys77Part1]
#print axioms firstPortKeys77

end Conjectures.Erdos.P931.FourThree
