module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue86_0_0 : firstRowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 86) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue86_0_0

theorem firstPortKey86_0_0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey86_0_0

theorem firstPortValue86_0_1 : firstRowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 86) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue86_0_1

theorem firstPortKey86_0_1 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey86_0_1

theorem firstPortValue86_0_2 : firstRowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 86) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue86_0_2

theorem firstPortKey86_0_2 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey86_0_2

theorem firstPortValues86Part0 : firstR86Part0.all firstRowOk = true := by
  simp only [firstR86Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue86_0_0, firstPortValue86_0_1, firstPortValue86_0_2]
#print axioms firstPortValues86Part0

theorem firstPortKeys86Part0 : firstR86Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR86Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey86_0_0, firstPortKey86_0_1, firstPortKey86_0_2, True.intro⟩
#print axioms firstPortKeys86Part0

theorem firstPortValues86 : firstR86.all firstRowOk = true := firstPortValues86Part0
#print axioms firstPortValues86

theorem firstPortKeys86 : firstR86.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys86Part0
#print axioms firstPortKeys86

end Conjectures.Erdos.P931.FourThree
