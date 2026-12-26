module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue24_0_0 : firstRowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue24_0_0

theorem firstPortKey24_0_0 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey24_0_0

theorem firstPortValue24_0_1 : firstRowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue24_0_1

theorem firstPortKey24_0_1 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey24_0_1

theorem firstPortValue24_0_2 : firstRowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue24_0_2

theorem firstPortKey24_0_2 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey24_0_2

theorem firstPortValue24_0_3 : firstRowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue24_0_3

theorem firstPortKey24_0_3 : decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey24_0_3

theorem firstPortValues24Part0 : firstR24Part0.all firstRowOk = true := by
  simp only [firstR24Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue24_0_0, firstPortValue24_0_1, firstPortValue24_0_2, firstPortValue24_0_3]
#print axioms firstPortValues24Part0

theorem firstPortKeys24Part0 : firstR24Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR24Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey24_0_0, firstPortKey24_0_1, firstPortKey24_0_2, firstPortKey24_0_3, True.intro⟩
#print axioms firstPortKeys24Part0

theorem firstPortValues24 : firstR24.all firstRowOk = true := firstPortValues24Part0
#print axioms firstPortValues24

theorem firstPortKeys24 : firstR24.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys24Part0
#print axioms firstPortKeys24

end Conjectures.Erdos.P931.FourThree
