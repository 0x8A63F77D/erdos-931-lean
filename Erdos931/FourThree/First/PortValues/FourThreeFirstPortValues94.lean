module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue94_0_0 : firstRowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 94) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue94_0_0

theorem firstPortKey94_0_0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey94_0_0

theorem firstPortValue94_0_1 : firstRowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 94) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue94_0_1

theorem firstPortKey94_0_1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey94_0_1

theorem firstPortValues94Part0 : firstR94Part0.all firstRowOk = true := by
  simp only [firstR94Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue94_0_0, firstPortValue94_0_1]
#print axioms firstPortValues94Part0

theorem firstPortKeys94Part0 : firstR94Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR94Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey94_0_0, firstPortKey94_0_1, True.intro⟩
#print axioms firstPortKeys94Part0

theorem firstPortValues94 : firstR94.all firstRowOk = true := firstPortValues94Part0
#print axioms firstPortValues94

theorem firstPortKeys94 : firstR94.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys94Part0
#print axioms firstPortKeys94

end Conjectures.Erdos.P931.FourThree
