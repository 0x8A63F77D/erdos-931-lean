module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue101_0_0 : firstRowOk ((101,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 101) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue101_0_0

theorem firstPortKey101_0_0 : decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey101_0_0

theorem firstPortValues101Part0 : firstR101Part0.all firstRowOk = true := by
  simp only [firstR101Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue101_0_0]
#print axioms firstPortValues101Part0

theorem firstPortKeys101Part0 : firstR101Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR101Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey101_0_0, True.intro⟩
#print axioms firstPortKeys101Part0

theorem firstPortValues101 : firstR101.all firstRowOk = true := firstPortValues101Part0
#print axioms firstPortValues101

theorem firstPortKeys101 : firstR101.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys101Part0
#print axioms firstPortKeys101

end Conjectures.Erdos.P931.FourThree
