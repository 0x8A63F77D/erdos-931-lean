module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue15_0_0 : firstRowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue15_0_0

theorem firstPortKey15_0_0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey15_0_0

theorem firstPortValue15_0_1 : firstRowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue15_0_1

theorem firstPortKey15_0_1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey15_0_1

theorem firstPortValue15_0_2 : firstRowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue15_0_2

theorem firstPortKey15_0_2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey15_0_2

theorem firstPortValue15_0_3 : firstRowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue15_0_3

theorem firstPortKey15_0_3 : decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey15_0_3

theorem firstPortValue15_0_4 : firstRowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue15_0_4

theorem firstPortKey15_0_4 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey15_0_4

theorem firstPortValue15_0_5 : firstRowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue15_0_5

theorem firstPortKey15_0_5 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey15_0_5

theorem firstPortValue15_0_6 : firstRowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue15_0_6

theorem firstPortKey15_0_6 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey15_0_6

theorem firstPortValue15_0_7 : firstRowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 15) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue15_0_7

theorem firstPortKey15_0_7 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey15_0_7

theorem firstPortValues15Part0 : firstR15Part0.all firstRowOk = true := by
  simp only [firstR15Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue15_0_0, firstPortValue15_0_1, firstPortValue15_0_2, firstPortValue15_0_3, firstPortValue15_0_4, firstPortValue15_0_5, firstPortValue15_0_6, firstPortValue15_0_7]
#print axioms firstPortValues15Part0

theorem firstPortKeys15Part0 : firstR15Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR15Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey15_0_0, firstPortKey15_0_1, firstPortKey15_0_2, firstPortKey15_0_3, firstPortKey15_0_4, firstPortKey15_0_5, firstPortKey15_0_6, firstPortKey15_0_7, True.intro⟩
#print axioms firstPortKeys15Part0

theorem firstPortValues15 : firstR15.all firstRowOk = true := firstPortValues15Part0
#print axioms firstPortValues15

theorem firstPortKeys15 : firstR15.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys15Part0
#print axioms firstPortKeys15

end Conjectures.Erdos.P931.FourThree
