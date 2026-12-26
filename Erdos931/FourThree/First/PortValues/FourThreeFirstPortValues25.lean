module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue25_0_0 : firstRowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue25_0_0

theorem firstPortKey25_0_0 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey25_0_0

theorem firstPortValue25_0_1 : firstRowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue25_0_1

theorem firstPortKey25_0_1 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey25_0_1

theorem firstPortValue25_0_2 : firstRowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue25_0_2

theorem firstPortKey25_0_2 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey25_0_2

theorem firstPortValue25_0_3 : firstRowOk ((25,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue25_0_3

theorem firstPortKey25_0_3 : decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey25_0_3

theorem firstPortValue25_0_4 : firstRowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue25_0_4

theorem firstPortKey25_0_4 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey25_0_4

theorem firstPortValue25_0_5 : firstRowOk ((25,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue25_0_5

theorem firstPortKey25_0_5 : decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey25_0_5

theorem firstPortValues25Part0 : firstR25Part0.all firstRowOk = true := by
  simp only [firstR25Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue25_0_0, firstPortValue25_0_1, firstPortValue25_0_2, firstPortValue25_0_3, firstPortValue25_0_4, firstPortValue25_0_5]
#print axioms firstPortValues25Part0

theorem firstPortKeys25Part0 : firstR25Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR25Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey25_0_0, firstPortKey25_0_1, firstPortKey25_0_2, firstPortKey25_0_3, firstPortKey25_0_4, firstPortKey25_0_5, True.intro⟩
#print axioms firstPortKeys25Part0

theorem firstPortValues25 : firstR25.all firstRowOk = true := firstPortValues25Part0
#print axioms firstPortValues25

theorem firstPortKeys25 : firstR25.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys25Part0
#print axioms firstPortKeys25

end Conjectures.Erdos.P931.FourThree
