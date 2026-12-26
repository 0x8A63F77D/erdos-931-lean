module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue125_0_0 : firstRowOk ((125,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 125) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue125_0_0

theorem firstPortKey125_0_0 : decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey125_0_0

theorem firstPortValues125Part0 : firstR125Part0.all firstRowOk = true := by
  simp only [firstR125Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue125_0_0]
#print axioms firstPortValues125Part0

theorem firstPortKeys125Part0 : firstR125Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR125Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey125_0_0, True.intro⟩
#print axioms firstPortKeys125Part0

theorem firstPortValues125 : firstR125.all firstRowOk = true := firstPortValues125Part0
#print axioms firstPortValues125

theorem firstPortKeys125 : firstR125.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys125Part0
#print axioms firstPortKeys125

end Conjectures.Erdos.P931.FourThree
