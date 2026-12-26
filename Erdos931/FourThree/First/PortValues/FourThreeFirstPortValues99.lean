module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue99_0_0 : firstRowOk ((99,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 99) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue99_0_0

theorem firstPortKey99_0_0 : decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey99_0_0

theorem firstPortValues99Part0 : firstR99Part0.all firstRowOk = true := by
  simp only [firstR99Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue99_0_0]
#print axioms firstPortValues99Part0

theorem firstPortKeys99Part0 : firstR99Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR99Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey99_0_0, True.intro⟩
#print axioms firstPortKeys99Part0

theorem firstPortValues99 : firstR99.all firstRowOk = true := firstPortValues99Part0
#print axioms firstPortValues99

theorem firstPortKeys99 : firstR99.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys99Part0
#print axioms firstPortKeys99

end Conjectures.Erdos.P931.FourThree
