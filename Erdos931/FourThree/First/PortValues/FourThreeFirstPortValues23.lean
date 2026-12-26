module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue23_0_0 : firstRowOk ((23,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 23) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue23_0_0

theorem firstPortKey23_0_0 : decide (((23,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey23_0_0

theorem firstPortValue23_0_1 : firstRowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 23) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue23_0_1

theorem firstPortKey23_0_1 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey23_0_1

theorem firstPortValue23_0_2 : firstRowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 23) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue23_0_2

theorem firstPortKey23_0_2 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey23_0_2

theorem firstPortValues23Part0 : firstR23Part0.all firstRowOk = true := by
  simp only [firstR23Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue23_0_0, firstPortValue23_0_1, firstPortValue23_0_2]
#print axioms firstPortValues23Part0

theorem firstPortKeys23Part0 : firstR23Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR23Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey23_0_0, firstPortKey23_0_1, firstPortKey23_0_2, True.intro⟩
#print axioms firstPortKeys23Part0

theorem firstPortValues23 : firstR23.all firstRowOk = true := firstPortValues23Part0
#print axioms firstPortValues23

theorem firstPortKeys23 : firstR23.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys23Part0
#print axioms firstPortKeys23

end Conjectures.Erdos.P931.FourThree
