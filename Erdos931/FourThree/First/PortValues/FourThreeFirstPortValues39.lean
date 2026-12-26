module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue39_0_0 : firstRowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 39) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue39_0_0

theorem firstPortKey39_0_0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey39_0_0

theorem firstPortValue39_0_1 : firstRowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 39) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue39_0_1

theorem firstPortKey39_0_1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey39_0_1

theorem firstPortValues39Part0 : firstR39Part0.all firstRowOk = true := by
  simp only [firstR39Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue39_0_0, firstPortValue39_0_1]
#print axioms firstPortValues39Part0

theorem firstPortKeys39Part0 : firstR39Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR39Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey39_0_0, firstPortKey39_0_1, True.intro⟩
#print axioms firstPortKeys39Part0

theorem firstPortValues39 : firstR39.all firstRowOk = true := firstPortValues39Part0
#print axioms firstPortValues39

theorem firstPortKeys39 : firstR39.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys39Part0
#print axioms firstPortKeys39

end Conjectures.Erdos.P931.FourThree
