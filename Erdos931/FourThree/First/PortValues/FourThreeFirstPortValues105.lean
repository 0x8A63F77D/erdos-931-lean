module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue105_0_0 : firstRowOk ((105,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 105) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue105_0_0

theorem firstPortKey105_0_0 : decide (((105,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey105_0_0

theorem firstPortValue105_0_1 : firstRowOk ((105,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 105) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue105_0_1

theorem firstPortKey105_0_1 : decide (((105,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey105_0_1

theorem firstPortValues105Part0 : firstR105Part0.all firstRowOk = true := by
  simp only [firstR105Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue105_0_0, firstPortValue105_0_1]
#print axioms firstPortValues105Part0

theorem firstPortKeys105Part0 : firstR105Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR105Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey105_0_0, firstPortKey105_0_1, True.intro⟩
#print axioms firstPortKeys105Part0

theorem firstPortValues105 : firstR105.all firstRowOk = true := firstPortValues105Part0
#print axioms firstPortValues105

theorem firstPortKeys105 : firstR105.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys105Part0
#print axioms firstPortKeys105

end Conjectures.Erdos.P931.FourThree
