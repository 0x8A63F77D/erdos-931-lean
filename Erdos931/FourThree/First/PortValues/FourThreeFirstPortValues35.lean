module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue35_0_0 : firstRowOk ((35,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 35) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue35_0_0

theorem firstPortKey35_0_0 : decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey35_0_0

theorem firstPortValue35_0_1 : firstRowOk ((35,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 35) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue35_0_1

theorem firstPortKey35_0_1 : decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey35_0_1

theorem firstPortValue35_0_2 : firstRowOk ((35,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 35) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue35_0_2

theorem firstPortKey35_0_2 : decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey35_0_2

theorem firstPortValue35_0_3 : firstRowOk ((35,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 35) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue35_0_3

theorem firstPortKey35_0_3 : decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey35_0_3

theorem firstPortValues35Part0 : firstR35Part0.all firstRowOk = true := by
  simp only [firstR35Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue35_0_0, firstPortValue35_0_1, firstPortValue35_0_2, firstPortValue35_0_3]
#print axioms firstPortValues35Part0

theorem firstPortKeys35Part0 : firstR35Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR35Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey35_0_0, firstPortKey35_0_1, firstPortKey35_0_2, firstPortKey35_0_3, True.intro⟩
#print axioms firstPortKeys35Part0

theorem firstPortValues35 : firstR35.all firstRowOk = true := firstPortValues35Part0
#print axioms firstPortValues35

theorem firstPortKeys35 : firstR35.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys35Part0
#print axioms firstPortKeys35

end Conjectures.Erdos.P931.FourThree
