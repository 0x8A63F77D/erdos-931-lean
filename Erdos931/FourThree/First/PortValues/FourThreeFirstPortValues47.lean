module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue47_0_0 : firstRowOk ((47,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 47) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue47_0_0

theorem firstPortKey47_0_0 : decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey47_0_0

theorem firstPortValue47_0_1 : firstRowOk ((47,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 47) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue47_0_1

theorem firstPortKey47_0_1 : decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey47_0_1

theorem firstPortValues47Part0 : firstR47Part0.all firstRowOk = true := by
  simp only [firstR47Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue47_0_0, firstPortValue47_0_1]
#print axioms firstPortValues47Part0

theorem firstPortKeys47Part0 : firstR47Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR47Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey47_0_0, firstPortKey47_0_1, True.intro⟩
#print axioms firstPortKeys47Part0

theorem firstPortValues47 : firstR47.all firstRowOk = true := firstPortValues47Part0
#print axioms firstPortValues47

theorem firstPortKeys47 : firstR47.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys47Part0
#print axioms firstPortKeys47

end Conjectures.Erdos.P931.FourThree
