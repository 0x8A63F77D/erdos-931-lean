module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue110_0_0 : firstRowOk ((110,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 110) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue110_0_0

theorem firstPortKey110_0_0 : decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey110_0_0

theorem firstPortValue110_0_1 : firstRowOk ((110,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 110) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue110_0_1

theorem firstPortKey110_0_1 : decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey110_0_1

theorem firstPortValues110Part0 : firstR110Part0.all firstRowOk = true := by
  simp only [firstR110Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue110_0_0, firstPortValue110_0_1]
#print axioms firstPortValues110Part0

theorem firstPortKeys110Part0 : firstR110Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR110Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey110_0_0, firstPortKey110_0_1, True.intro⟩
#print axioms firstPortKeys110Part0

theorem firstPortValues110 : firstR110.all firstRowOk = true := firstPortValues110Part0
#print axioms firstPortValues110

theorem firstPortKeys110 : firstR110.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys110Part0
#print axioms firstPortKeys110

end Conjectures.Erdos.P931.FourThree
