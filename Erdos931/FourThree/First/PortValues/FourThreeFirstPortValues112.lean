module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue112_0_0 : firstRowOk ((112,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 112) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue112_0_0

theorem firstPortKey112_0_0 : decide (((112,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey112_0_0

theorem firstPortValues112Part0 : firstR112Part0.all firstRowOk = true := by
  simp only [firstR112Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue112_0_0]
#print axioms firstPortValues112Part0

theorem firstPortKeys112Part0 : firstR112Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR112Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey112_0_0, True.intro⟩
#print axioms firstPortKeys112Part0

theorem firstPortValues112 : firstR112.all firstRowOk = true := firstPortValues112Part0
#print axioms firstPortValues112

theorem firstPortKeys112 : firstR112.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys112Part0
#print axioms firstPortKeys112

end Conjectures.Erdos.P931.FourThree
