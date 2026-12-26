module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue102_0_0 : firstRowOk ((102,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 102) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue102_0_0

theorem firstPortKey102_0_0 : decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey102_0_0

theorem firstPortValue102_0_1 : firstRowOk ((102,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 102) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue102_0_1

theorem firstPortKey102_0_1 : decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey102_0_1

theorem firstPortValues102Part0 : firstR102Part0.all firstRowOk = true := by
  simp only [firstR102Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue102_0_0, firstPortValue102_0_1]
#print axioms firstPortValues102Part0

theorem firstPortKeys102Part0 : firstR102Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR102Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey102_0_0, firstPortKey102_0_1, True.intro⟩
#print axioms firstPortKeys102Part0

theorem firstPortValues102 : firstR102.all firstRowOk = true := firstPortValues102Part0
#print axioms firstPortValues102

theorem firstPortKeys102 : firstR102.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys102Part0
#print axioms firstPortKeys102

end Conjectures.Erdos.P931.FourThree
