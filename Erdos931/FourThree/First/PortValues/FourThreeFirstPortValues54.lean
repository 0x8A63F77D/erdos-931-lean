module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue54_0_0 : firstRowOk ((54,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 54) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue54_0_0

theorem firstPortKey54_0_0 : decide (((54,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey54_0_0

theorem firstPortValues54Part0 : firstR54Part0.all firstRowOk = true := by
  simp only [firstR54Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue54_0_0]
#print axioms firstPortValues54Part0

theorem firstPortKeys54Part0 : firstR54Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR54Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey54_0_0, True.intro⟩
#print axioms firstPortKeys54Part0

theorem firstPortValues54 : firstR54.all firstRowOk = true := firstPortValues54Part0
#print axioms firstPortValues54

theorem firstPortKeys54 : firstR54.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys54Part0
#print axioms firstPortKeys54

end Conjectures.Erdos.P931.FourThree
