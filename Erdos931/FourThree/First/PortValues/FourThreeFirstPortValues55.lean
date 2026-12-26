module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue55_0_0 : firstRowOk ((55,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 55) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue55_0_0

theorem firstPortKey55_0_0 : decide (((55,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey55_0_0

theorem firstPortValue55_0_1 : firstRowOk ((55,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 55) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue55_0_1

theorem firstPortKey55_0_1 : decide (((55,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey55_0_1

theorem firstPortValues55Part0 : firstR55Part0.all firstRowOk = true := by
  simp only [firstR55Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue55_0_0, firstPortValue55_0_1]
#print axioms firstPortValues55Part0

theorem firstPortKeys55Part0 : firstR55Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR55Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey55_0_0, firstPortKey55_0_1, True.intro⟩
#print axioms firstPortKeys55Part0

theorem firstPortValues55 : firstR55.all firstRowOk = true := firstPortValues55Part0
#print axioms firstPortValues55

theorem firstPortKeys55 : firstR55.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys55Part0
#print axioms firstPortKeys55

end Conjectures.Erdos.P931.FourThree
