module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue92_0_0 : firstRowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 92) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue92_0_0

theorem firstPortKey92_0_0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey92_0_0

theorem firstPortValue92_0_1 : firstRowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 92) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue92_0_1

theorem firstPortKey92_0_1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey92_0_1

theorem firstPortValues92Part0 : firstR92Part0.all firstRowOk = true := by
  simp only [firstR92Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue92_0_0, firstPortValue92_0_1]
#print axioms firstPortValues92Part0

theorem firstPortKeys92Part0 : firstR92Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR92Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey92_0_0, firstPortKey92_0_1, True.intro⟩
#print axioms firstPortKeys92Part0

theorem firstPortValues92 : firstR92.all firstRowOk = true := firstPortValues92Part0
#print axioms firstPortValues92

theorem firstPortKeys92 : firstR92.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys92Part0
#print axioms firstPortKeys92

end Conjectures.Erdos.P931.FourThree
