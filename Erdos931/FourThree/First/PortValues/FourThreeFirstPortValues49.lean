module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue49_0_0 : firstRowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 49) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue49_0_0

theorem firstPortKey49_0_0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey49_0_0

theorem firstPortValues49Part0 : firstR49Part0.all firstRowOk = true := by
  simp only [firstR49Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue49_0_0]
#print axioms firstPortValues49Part0

theorem firstPortKeys49Part0 : firstR49Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR49Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey49_0_0, True.intro⟩
#print axioms firstPortKeys49Part0

theorem firstPortValues49 : firstR49.all firstRowOk = true := firstPortValues49Part0
#print axioms firstPortValues49

theorem firstPortKeys49 : firstR49.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys49Part0
#print axioms firstPortKeys49

end Conjectures.Erdos.P931.FourThree
