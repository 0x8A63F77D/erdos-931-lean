module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue17_0_0 : firstRowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 17) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue17_0_0

theorem firstPortKey17_0_0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey17_0_0

theorem firstPortValue17_0_1 : firstRowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 17) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue17_0_1

theorem firstPortKey17_0_1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey17_0_1

theorem firstPortValue17_0_2 : firstRowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 17) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue17_0_2

theorem firstPortKey17_0_2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey17_0_2

theorem firstPortValue17_0_3 : firstRowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 17) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue17_0_3

theorem firstPortKey17_0_3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey17_0_3

theorem firstPortValue17_0_4 : firstRowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 17) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue17_0_4

theorem firstPortKey17_0_4 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey17_0_4

theorem firstPortValue17_0_5 : firstRowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 17) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue17_0_5

theorem firstPortKey17_0_5 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey17_0_5

theorem firstPortValues17Part0 : firstR17Part0.all firstRowOk = true := by
  simp only [firstR17Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue17_0_0, firstPortValue17_0_1, firstPortValue17_0_2, firstPortValue17_0_3, firstPortValue17_0_4, firstPortValue17_0_5]
#print axioms firstPortValues17Part0

theorem firstPortKeys17Part0 : firstR17Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR17Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey17_0_0, firstPortKey17_0_1, firstPortKey17_0_2, firstPortKey17_0_3, firstPortKey17_0_4, firstPortKey17_0_5, True.intro⟩
#print axioms firstPortKeys17Part0

theorem firstPortValues17 : firstR17.all firstRowOk = true := firstPortValues17Part0
#print axioms firstPortValues17

theorem firstPortKeys17 : firstR17.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys17Part0
#print axioms firstPortKeys17

end Conjectures.Erdos.P931.FourThree
