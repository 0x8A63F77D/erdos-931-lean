module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue32_0_0 : firstRowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 32) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue32_0_0

theorem firstPortKey32_0_0 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey32_0_0

theorem firstPortValue32_0_1 : firstRowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 32) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue32_0_1

theorem firstPortKey32_0_1 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey32_0_1

theorem firstPortValue32_0_2 : firstRowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 32) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue32_0_2

theorem firstPortKey32_0_2 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey32_0_2

theorem firstPortValue32_0_3 : firstRowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 32) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue32_0_3

theorem firstPortKey32_0_3 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey32_0_3

theorem firstPortValues32Part0 : firstR32Part0.all firstRowOk = true := by
  simp only [firstR32Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue32_0_0, firstPortValue32_0_1, firstPortValue32_0_2, firstPortValue32_0_3]
#print axioms firstPortValues32Part0

theorem firstPortKeys32Part0 : firstR32Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR32Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey32_0_0, firstPortKey32_0_1, firstPortKey32_0_2, firstPortKey32_0_3, True.intro⟩
#print axioms firstPortKeys32Part0

theorem firstPortValues32 : firstR32.all firstRowOk = true := firstPortValues32Part0
#print axioms firstPortValues32

theorem firstPortKeys32 : firstR32.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys32Part0
#print axioms firstPortKeys32

end Conjectures.Erdos.P931.FourThree
