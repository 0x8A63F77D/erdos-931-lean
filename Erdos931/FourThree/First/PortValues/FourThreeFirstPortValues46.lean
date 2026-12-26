module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue46_0_0 : firstRowOk ((46,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 46) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue46_0_0

theorem firstPortKey46_0_0 : decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey46_0_0

theorem firstPortValues46Part0 : firstR46Part0.all firstRowOk = true := by
  simp only [firstR46Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue46_0_0]
#print axioms firstPortValues46Part0

theorem firstPortKeys46Part0 : firstR46Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR46Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey46_0_0, True.intro⟩
#print axioms firstPortKeys46Part0

theorem firstPortValues46 : firstR46.all firstRowOk = true := firstPortValues46Part0
#print axioms firstPortValues46

theorem firstPortKeys46 : firstR46.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys46Part0
#print axioms firstPortKeys46

end Conjectures.Erdos.P931.FourThree
