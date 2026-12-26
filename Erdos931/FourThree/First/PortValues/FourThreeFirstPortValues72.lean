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
