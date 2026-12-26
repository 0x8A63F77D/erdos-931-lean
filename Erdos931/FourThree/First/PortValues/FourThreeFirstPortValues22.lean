module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue22_0_0 : firstRowOk ((22,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue22_0_0

theorem firstPortKey22_0_0 : decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey22_0_0

theorem firstPortValue22_0_1 : firstRowOk ((22,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue22_0_1

theorem firstPortKey22_0_1 : decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey22_0_1

theorem firstPortValue22_0_2 : firstRowOk ((22,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue22_0_2

theorem firstPortKey22_0_2 : decide (((22,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey22_0_2

theorem firstPortValue22_0_3 : firstRowOk ((22,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue22_0_3

theorem firstPortKey22_0_3 : decide (((22,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey22_0_3

theorem firstPortValue22_0_4 : firstRowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue22_0_4

theorem firstPortKey22_0_4 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey22_0_4

theorem firstPortValues22Part0 : firstR22Part0.all firstRowOk = true := by
  simp only [firstR22Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue22_0_0, firstPortValue22_0_1, firstPortValue22_0_2, firstPortValue22_0_3, firstPortValue22_0_4]
#print axioms firstPortValues22Part0

theorem firstPortKeys22Part0 : firstR22Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR22Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey22_0_0, firstPortKey22_0_1, firstPortKey22_0_2, firstPortKey22_0_3, firstPortKey22_0_4, True.intro⟩
#print axioms firstPortKeys22Part0

theorem firstPortValues22 : firstR22.all firstRowOk = true := firstPortValues22Part0
#print axioms firstPortValues22

theorem firstPortKeys22 : firstR22.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys22Part0
#print axioms firstPortKeys22

end Conjectures.Erdos.P931.FourThree
