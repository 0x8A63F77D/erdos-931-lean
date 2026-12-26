module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue79_0_0 : firstRowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue79_0_0

theorem firstPortKey79_0_0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey79_0_0

theorem firstPortValue79_0_1 : firstRowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue79_0_1

theorem firstPortKey79_0_1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey79_0_1

theorem firstPortValue79_0_2 : firstRowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue79_0_2

theorem firstPortKey79_0_2 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey79_0_2

theorem firstPortValue79_0_3 : firstRowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue79_0_3

theorem firstPortKey79_0_3 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey79_0_3

theorem firstPortValue79_0_4 : firstRowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue79_0_4

theorem firstPortKey79_0_4 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey79_0_4

theorem firstPortValue79_0_5 : firstRowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue79_0_5

theorem firstPortKey79_0_5 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey79_0_5

theorem firstPortValues79Part0 : firstR79Part0.all firstRowOk = true := by
  simp only [firstR79Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue79_0_0, firstPortValue79_0_1, firstPortValue79_0_2, firstPortValue79_0_3, firstPortValue79_0_4, firstPortValue79_0_5]
#print axioms firstPortValues79Part0

theorem firstPortKeys79Part0 : firstR79Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR79Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey79_0_0, firstPortKey79_0_1, firstPortKey79_0_2, firstPortKey79_0_3, firstPortKey79_0_4, firstPortKey79_0_5, True.intro⟩
#print axioms firstPortKeys79Part0

theorem firstPortValues79 : firstR79.all firstRowOk = true := firstPortValues79Part0
#print axioms firstPortValues79

theorem firstPortKeys79 : firstR79.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys79Part0
#print axioms firstPortKeys79

end Conjectures.Erdos.P931.FourThree
