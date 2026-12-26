module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue21_0_0 : firstRowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue21_0_0

theorem firstPortKey21_0_0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey21_0_0

theorem firstPortValue21_0_1 : firstRowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue21_0_1

theorem firstPortKey21_0_1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey21_0_1

theorem firstPortValue21_0_2 : firstRowOk ((21,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue21_0_2

theorem firstPortKey21_0_2 : decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey21_0_2

theorem firstPortValue21_0_3 : firstRowOk ((21,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue21_0_3

theorem firstPortKey21_0_3 : decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey21_0_3

theorem firstPortValue21_0_4 : firstRowOk ((21,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry4.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup4]
  decide +kernel
#print axioms firstPortValue21_0_4

theorem firstPortKey21_0_4 : decide (((21,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey21_0_4

theorem firstPortValue21_0_5 : firstRowOk ((21,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue21_0_5

theorem firstPortKey21_0_5 : decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey21_0_5

theorem firstPortValue21_0_6 : firstRowOk ((21,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue21_0_6

theorem firstPortKey21_0_6 : decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey21_0_6

theorem firstPortValue21_0_7 : firstRowOk ((21,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry10.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup10]
  decide +kernel
#print axioms firstPortValue21_0_7

theorem firstPortKey21_0_7 : decide (((21,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey21_0_7

theorem firstPortValues21Part0 : firstR21Part0.all firstRowOk = true := by
  simp only [firstR21Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue21_0_0, firstPortValue21_0_1, firstPortValue21_0_2, firstPortValue21_0_3, firstPortValue21_0_4, firstPortValue21_0_5, firstPortValue21_0_6, firstPortValue21_0_7]
#print axioms firstPortValues21Part0

theorem firstPortKeys21Part0 : firstR21Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey21_0_0, firstPortKey21_0_1, firstPortKey21_0_2, firstPortKey21_0_3, firstPortKey21_0_4, firstPortKey21_0_5, firstPortKey21_0_6, firstPortKey21_0_7, True.intro⟩
#print axioms firstPortKeys21Part0

theorem firstPortValue21_1_0 : firstRowOk ((21,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry14.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup14]
  decide +kernel
#print axioms firstPortValue21_1_0

theorem firstPortKey21_1_0 : decide (((21,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey21_1_0

theorem firstPortValues21Part1 : firstR21Part1.all firstRowOk = true := by
  simp only [firstR21Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue21_1_0]
#print axioms firstPortValues21Part1

theorem firstPortKeys21Part1 : firstR21Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey21_1_0, True.intro⟩
#print axioms firstPortKeys21Part1

theorem firstPortValues21 : firstR21.all firstRowOk = true := by
  simp only [firstR21, List.all_append, Bool.true_and, firstPortValues21Part0, firstPortValues21Part1]
#print axioms firstPortValues21

theorem firstPortKeys21 : firstR21.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21, List.all_append, Bool.true_and, firstPortKeys21Part0, firstPortKeys21Part1]
#print axioms firstPortKeys21

end Conjectures.Erdos.P931.FourThree
