module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue26_0_0 : firstRowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue26_0_0

theorem firstPortKey26_0_0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey26_0_0

theorem firstPortValue26_0_1 : firstRowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue26_0_1

theorem firstPortKey26_0_1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey26_0_1

theorem firstPortValue26_0_2 : firstRowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue26_0_2

theorem firstPortKey26_0_2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey26_0_2

theorem firstPortValue26_0_3 : firstRowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue26_0_3

theorem firstPortKey26_0_3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey26_0_3

theorem firstPortValue26_0_4 : firstRowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue26_0_4

theorem firstPortKey26_0_4 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey26_0_4

theorem firstPortValue26_0_5 : firstRowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue26_0_5

theorem firstPortKey26_0_5 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey26_0_5

theorem firstPortValue26_0_6 : firstRowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue26_0_6

theorem firstPortKey26_0_6 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey26_0_6

theorem firstPortValue26_0_7 : firstRowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue26_0_7

theorem firstPortKey26_0_7 : decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey26_0_7

theorem firstPortValues26Part0 : firstR26Part0.all firstRowOk = true := by
  simp only [firstR26Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue26_0_0, firstPortValue26_0_1, firstPortValue26_0_2, firstPortValue26_0_3, firstPortValue26_0_4, firstPortValue26_0_5, firstPortValue26_0_6, firstPortValue26_0_7]
#print axioms firstPortValues26Part0

theorem firstPortKeys26Part0 : firstR26Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR26Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey26_0_0, firstPortKey26_0_1, firstPortKey26_0_2, firstPortKey26_0_3, firstPortKey26_0_4, firstPortKey26_0_5, firstPortKey26_0_6, firstPortKey26_0_7, True.intro⟩
#print axioms firstPortKeys26Part0

theorem firstPortValue26_1_0 : firstRowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue26_1_0

theorem firstPortKey26_1_0 : decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey26_1_0

theorem firstPortValues26Part1 : firstR26Part1.all firstRowOk = true := by
  simp only [firstR26Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue26_1_0]
#print axioms firstPortValues26Part1

theorem firstPortKeys26Part1 : firstR26Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR26Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey26_1_0, True.intro⟩
#print axioms firstPortKeys26Part1

theorem firstPortValues26 : firstR26.all firstRowOk = true := by
  simp only [firstR26, List.all_append, Bool.true_and, firstPortValues26Part0, firstPortValues26Part1]
#print axioms firstPortValues26

theorem firstPortKeys26 : firstR26.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR26, List.all_append, Bool.true_and, firstPortKeys26Part0, firstPortKeys26Part1]
#print axioms firstPortKeys26

end Conjectures.Erdos.P931.FourThree
