module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue33_0_0 : firstRowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 33) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue33_0_0

theorem firstPortKey33_0_0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey33_0_0

theorem firstPortValue33_0_1 : firstRowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 33) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue33_0_1

theorem firstPortKey33_0_1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey33_0_1

theorem firstPortValue33_0_2 : firstRowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 33) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue33_0_2

theorem firstPortKey33_0_2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey33_0_2

theorem firstPortValue33_0_3 : firstRowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 33) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue33_0_3

theorem firstPortKey33_0_3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey33_0_3

theorem firstPortValue33_0_4 : firstRowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 33) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue33_0_4

theorem firstPortKey33_0_4 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey33_0_4

theorem firstPortValue33_0_5 : firstRowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 33) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue33_0_5

theorem firstPortKey33_0_5 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey33_0_5

theorem firstPortValues33Part0 : firstR33Part0.all firstRowOk = true := by
  simp only [firstR33Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue33_0_0, firstPortValue33_0_1, firstPortValue33_0_2, firstPortValue33_0_3, firstPortValue33_0_4, firstPortValue33_0_5]
#print axioms firstPortValues33Part0

theorem firstPortKeys33Part0 : firstR33Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR33Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey33_0_0, firstPortKey33_0_1, firstPortKey33_0_2, firstPortKey33_0_3, firstPortKey33_0_4, firstPortKey33_0_5, True.intro⟩
#print axioms firstPortKeys33Part0

theorem firstPortValues33 : firstR33.all firstRowOk = true := firstPortValues33Part0
#print axioms firstPortValues33

theorem firstPortKeys33 : firstR33.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys33Part0
#print axioms firstPortKeys33

end Conjectures.Erdos.P931.FourThree
