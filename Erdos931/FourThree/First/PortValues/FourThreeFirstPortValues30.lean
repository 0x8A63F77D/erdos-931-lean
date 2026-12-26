module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue30_0_0 : firstRowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 30) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue30_0_0

theorem firstPortKey30_0_0 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey30_0_0

theorem firstPortValues30Part0 : firstR30Part0.all firstRowOk = true := by
  simp only [firstR30Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue30_0_0]
#print axioms firstPortValues30Part0

theorem firstPortKeys30Part0 : firstR30Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR30Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey30_0_0, True.intro⟩
#print axioms firstPortKeys30Part0

theorem firstPortValues30 : firstR30.all firstRowOk = true := firstPortValues30Part0
#print axioms firstPortValues30

theorem firstPortKeys30 : firstR30.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys30Part0
#print axioms firstPortKeys30

end Conjectures.Erdos.P931.FourThree
