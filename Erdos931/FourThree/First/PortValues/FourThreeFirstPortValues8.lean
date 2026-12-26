module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue8_0_0 : firstRowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue8_0_0

theorem firstPortKey8_0_0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey8_0_0

theorem firstPortValue8_0_1 : firstRowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue8_0_1

theorem firstPortKey8_0_1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey8_0_1

theorem firstPortValue8_0_2 : firstRowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue8_0_2

theorem firstPortKey8_0_2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey8_0_2

theorem firstPortValue8_0_3 : firstRowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue8_0_3

theorem firstPortKey8_0_3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey8_0_3

theorem firstPortValue8_0_4 : firstRowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry4.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup4]
  decide +kernel
#print axioms firstPortValue8_0_4

theorem firstPortKey8_0_4 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey8_0_4

theorem firstPortValue8_0_5 : firstRowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue8_0_5

theorem firstPortKey8_0_5 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey8_0_5

theorem firstPortValue8_0_6 : firstRowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue8_0_6

theorem firstPortKey8_0_6 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey8_0_6

theorem firstPortValue8_0_7 : firstRowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry10.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup10]
  decide +kernel
#print axioms firstPortValue8_0_7

theorem firstPortKey8_0_7 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey8_0_7

theorem firstPortValues8Part0 : firstR8Part0.all firstRowOk = true := by
  simp only [firstR8Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue8_0_0, firstPortValue8_0_1, firstPortValue8_0_2, firstPortValue8_0_3, firstPortValue8_0_4, firstPortValue8_0_5, firstPortValue8_0_6, firstPortValue8_0_7]
#print axioms firstPortValues8Part0

theorem firstPortKeys8Part0 : firstR8Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR8Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey8_0_0, firstPortKey8_0_1, firstPortKey8_0_2, firstPortKey8_0_3, firstPortKey8_0_4, firstPortKey8_0_5, firstPortKey8_0_6, firstPortKey8_0_7, True.intro⟩
#print axioms firstPortKeys8Part0

theorem firstPortValue8_1_0 : firstRowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry14.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup14]
  decide +kernel
#print axioms firstPortValue8_1_0

theorem firstPortKey8_1_0 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey8_1_0

theorem firstPortValue8_1_1 : firstRowOk ((8,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry24.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup24]
  decide +kernel
#print axioms firstPortValue8_1_1

theorem firstPortKey8_1_1 : decide (((8,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey8_1_1

theorem firstPortValue8_1_2 : firstRowOk ((8,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry25.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup25]
  decide +kernel
#print axioms firstPortValue8_1_2

theorem firstPortKey8_1_2 : decide (((8,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey8_1_2

theorem firstPortValue8_1_3 : firstRowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue8_1_3

theorem firstPortKey8_1_3 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey8_1_3

theorem firstPortValue8_1_4 : firstRowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue8_1_4

theorem firstPortKey8_1_4 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey8_1_4

theorem firstPortValue8_1_5 : firstRowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue8_1_5

theorem firstPortKey8_1_5 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey8_1_5

theorem firstPortValue8_1_6 : firstRowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 8) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue8_1_6

theorem firstPortKey8_1_6 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey8_1_6

theorem firstPortValues8Part1 : firstR8Part1.all firstRowOk = true := by
  simp only [firstR8Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue8_1_0, firstPortValue8_1_1, firstPortValue8_1_2, firstPortValue8_1_3, firstPortValue8_1_4, firstPortValue8_1_5, firstPortValue8_1_6]
#print axioms firstPortValues8Part1

theorem firstPortKeys8Part1 : firstR8Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR8Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey8_1_0, firstPortKey8_1_1, firstPortKey8_1_2, firstPortKey8_1_3, firstPortKey8_1_4, firstPortKey8_1_5, firstPortKey8_1_6, True.intro⟩
#print axioms firstPortKeys8Part1

theorem firstPortValues8 : firstR8.all firstRowOk = true := by
  simp only [firstR8, List.all_append, Bool.true_and, firstPortValues8Part0, firstPortValues8Part1]
#print axioms firstPortValues8

theorem firstPortKeys8 : firstR8.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR8, List.all_append, Bool.true_and, firstPortKeys8Part0, firstPortKeys8Part1]
#print axioms firstPortKeys8

end Conjectures.Erdos.P931.FourThree
