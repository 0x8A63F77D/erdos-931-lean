module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue109_0_0 : firstRowOk ((109,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 109) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue109_0_0

theorem firstPortKey109_0_0 : decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey109_0_0

theorem firstPortValues109Part0 : firstR109Part0.all firstRowOk = true := by
  simp only [firstR109Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue109_0_0]
#print axioms firstPortValues109Part0

theorem firstPortKeys109Part0 : firstR109Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR109Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey109_0_0, True.intro⟩
#print axioms firstPortKeys109Part0

theorem firstPortValues109 : firstR109.all firstRowOk = true := firstPortValues109Part0
#print axioms firstPortValues109

theorem firstPortKeys109 : firstR109.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys109Part0
#print axioms firstPortKeys109

end Conjectures.Erdos.P931.FourThree
