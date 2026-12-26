module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue85_0_0 : firstRowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue85_0_0

theorem firstPortKey85_0_0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey85_0_0

theorem firstPortValue85_0_1 : firstRowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue85_0_1

theorem firstPortKey85_0_1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey85_0_1

theorem firstPortValue85_0_2 : firstRowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue85_0_2

theorem firstPortKey85_0_2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey85_0_2

theorem firstPortValue85_0_3 : firstRowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue85_0_3

theorem firstPortKey85_0_3 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey85_0_3

theorem firstPortValue85_0_4 : firstRowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue85_0_4

theorem firstPortKey85_0_4 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey85_0_4

theorem firstPortValues85Part0 : firstR85Part0.all firstRowOk = true := by
  simp only [firstR85Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue85_0_0, firstPortValue85_0_1, firstPortValue85_0_2, firstPortValue85_0_3, firstPortValue85_0_4]
#print axioms firstPortValues85Part0

theorem firstPortKeys85Part0 : firstR85Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR85Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey85_0_0, firstPortKey85_0_1, firstPortKey85_0_2, firstPortKey85_0_3, firstPortKey85_0_4, True.intro⟩
#print axioms firstPortKeys85Part0

theorem firstPortValues85 : firstR85.all firstRowOk = true := firstPortValues85Part0
#print axioms firstPortValues85

theorem firstPortKeys85 : firstR85.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys85Part0
#print axioms firstPortKeys85

end Conjectures.Erdos.P931.FourThree
