module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue10_0_0 : firstRowOk ((10,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue10_0_0

theorem firstPortKey10_0_0 : decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey10_0_0

theorem firstPortValue10_0_1 : firstRowOk ((10,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue10_0_1

theorem firstPortKey10_0_1 : decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey10_0_1

theorem firstPortValue10_0_2 : firstRowOk ((10,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue10_0_2

theorem firstPortKey10_0_2 : decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey10_0_2

theorem firstPortValue10_0_3 : firstRowOk ((10,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue10_0_3

theorem firstPortKey10_0_3 : decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey10_0_3

theorem firstPortValue10_0_4 : firstRowOk ((10,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue10_0_4

theorem firstPortKey10_0_4 : decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey10_0_4

theorem firstPortValue10_0_5 : firstRowOk ((10,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue10_0_5

theorem firstPortKey10_0_5 : decide (((10,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey10_0_5

theorem firstPortValue10_0_6 : firstRowOk ((10,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue10_0_6

theorem firstPortKey10_0_6 : decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey10_0_6

theorem firstPortValue10_0_7 : firstRowOk ((10,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue10_0_7

theorem firstPortKey10_0_7 : decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey10_0_7

theorem firstPortValues10Part0 : firstR10Part0.all firstRowOk = true := by
  simp only [firstR10Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue10_0_0, firstPortValue10_0_1, firstPortValue10_0_2, firstPortValue10_0_3, firstPortValue10_0_4, firstPortValue10_0_5, firstPortValue10_0_6, firstPortValue10_0_7]
#print axioms firstPortValues10Part0

theorem firstPortKeys10Part0 : firstR10Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey10_0_0, firstPortKey10_0_1, firstPortKey10_0_2, firstPortKey10_0_3, firstPortKey10_0_4, firstPortKey10_0_5, firstPortKey10_0_6, firstPortKey10_0_7, True.intro⟩
#print axioms firstPortKeys10Part0

theorem firstPortValue10_1_0 : firstRowOk ((10,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue10_1_0

theorem firstPortKey10_1_0 : decide (((10,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey10_1_0

theorem firstPortValue10_1_1 : firstRowOk ((10,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue10_1_1

theorem firstPortKey10_1_1 : decide (((10,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey10_1_1

theorem firstPortValue10_1_2 : firstRowOk ((10,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue10_1_2

theorem firstPortKey10_1_2 : decide (((10,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey10_1_2

theorem firstPortValue10_1_3 : firstRowOk ((10,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue10_1_3

theorem firstPortKey10_1_3 : decide (((10,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey10_1_3

theorem firstPortValues10Part1 : firstR10Part1.all firstRowOk = true := by
  simp only [firstR10Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue10_1_0, firstPortValue10_1_1, firstPortValue10_1_2, firstPortValue10_1_3]
#print axioms firstPortValues10Part1

theorem firstPortKeys10Part1 : firstR10Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey10_1_0, firstPortKey10_1_1, firstPortKey10_1_2, firstPortKey10_1_3, True.intro⟩
#print axioms firstPortKeys10Part1

theorem firstPortValues10 : firstR10.all firstRowOk = true := by
  simp only [firstR10, List.all_append, Bool.true_and, firstPortValues10Part0, firstPortValues10Part1]
#print axioms firstPortValues10

theorem firstPortKeys10 : firstR10.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10, List.all_append, Bool.true_and, firstPortKeys10Part0, firstPortKeys10Part1]
#print axioms firstPortKeys10

end Conjectures.Erdos.P931.FourThree
