module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue11_0_0 : firstRowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue11_0_0

theorem firstPortKey11_0_0 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey11_0_0

theorem firstPortValue11_0_1 : firstRowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue11_0_1

theorem firstPortKey11_0_1 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey11_0_1

theorem firstPortValue11_0_2 : firstRowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue11_0_2

theorem firstPortKey11_0_2 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey11_0_2

theorem firstPortValue11_0_3 : firstRowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue11_0_3

theorem firstPortKey11_0_3 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey11_0_3

theorem firstPortValue11_0_4 : firstRowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue11_0_4

theorem firstPortKey11_0_4 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey11_0_4

theorem firstPortValue11_0_5 : firstRowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue11_0_5

theorem firstPortKey11_0_5 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey11_0_5

theorem firstPortValue11_0_6 : firstRowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue11_0_6

theorem firstPortKey11_0_6 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey11_0_6

theorem firstPortValue11_0_7 : firstRowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue11_0_7

theorem firstPortKey11_0_7 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey11_0_7

theorem firstPortValues11Part0 : firstR11Part0.all firstRowOk = true := by
  simp only [firstR11Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue11_0_0, firstPortValue11_0_1, firstPortValue11_0_2, firstPortValue11_0_3, firstPortValue11_0_4, firstPortValue11_0_5, firstPortValue11_0_6, firstPortValue11_0_7]
#print axioms firstPortValues11Part0

theorem firstPortKeys11Part0 : firstR11Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey11_0_0, firstPortKey11_0_1, firstPortKey11_0_2, firstPortKey11_0_3, firstPortKey11_0_4, firstPortKey11_0_5, firstPortKey11_0_6, firstPortKey11_0_7, True.intro⟩
#print axioms firstPortKeys11Part0

theorem firstPortValue11_1_0 : firstRowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue11_1_0

theorem firstPortKey11_1_0 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey11_1_0

theorem firstPortValue11_1_1 : firstRowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue11_1_1

theorem firstPortKey11_1_1 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey11_1_1

theorem firstPortValue11_1_2 : firstRowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue11_1_2

theorem firstPortKey11_1_2 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey11_1_2

theorem firstPortValue11_1_3 : firstRowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue11_1_3

theorem firstPortKey11_1_3 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey11_1_3

theorem firstPortValue11_1_4 : firstRowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue11_1_4

theorem firstPortKey11_1_4 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey11_1_4

theorem firstPortValue11_1_5 : firstRowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue11_1_5

theorem firstPortKey11_1_5 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey11_1_5

theorem firstPortValue11_1_6 : firstRowOk ((11,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue11_1_6

theorem firstPortKey11_1_6 : decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey11_1_6

theorem firstPortValue11_1_7 : firstRowOk ((11,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue11_1_7

theorem firstPortKey11_1_7 : decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey11_1_7

theorem firstPortValues11Part1 : firstR11Part1.all firstRowOk = true := by
  simp only [firstR11Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue11_1_0, firstPortValue11_1_1, firstPortValue11_1_2, firstPortValue11_1_3, firstPortValue11_1_4, firstPortValue11_1_5, firstPortValue11_1_6, firstPortValue11_1_7]
#print axioms firstPortValues11Part1

theorem firstPortKeys11Part1 : firstR11Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey11_1_0, firstPortKey11_1_1, firstPortKey11_1_2, firstPortKey11_1_3, firstPortKey11_1_4, firstPortKey11_1_5, firstPortKey11_1_6, firstPortKey11_1_7, True.intro⟩
#print axioms firstPortKeys11Part1

theorem firstPortValues11 : firstR11.all firstRowOk = true := by
  simp only [firstR11, List.all_append, Bool.true_and, firstPortValues11Part0, firstPortValues11Part1]
#print axioms firstPortValues11

theorem firstPortKeys11 : firstR11.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11, List.all_append, Bool.true_and, firstPortKeys11Part0, firstPortKeys11Part1]
#print axioms firstPortKeys11

end Conjectures.Erdos.P931.FourThree
