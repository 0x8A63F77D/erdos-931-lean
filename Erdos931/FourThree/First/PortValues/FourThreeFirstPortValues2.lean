module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue2_0_0 : firstRowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue2_0_0

theorem firstPortKey2_0_0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey2_0_0

theorem firstPortValue2_0_1 : firstRowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue2_0_1

theorem firstPortKey2_0_1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey2_0_1

theorem firstPortValue2_0_2 : firstRowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue2_0_2

theorem firstPortKey2_0_2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey2_0_2

theorem firstPortValue2_0_3 : firstRowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue2_0_3

theorem firstPortKey2_0_3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey2_0_3

theorem firstPortValue2_0_4 : firstRowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue2_0_4

theorem firstPortKey2_0_4 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey2_0_4

theorem firstPortValue2_0_5 : firstRowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue2_0_5

theorem firstPortKey2_0_5 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey2_0_5

theorem firstPortValue2_0_6 : firstRowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry24.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup24]
  decide +kernel
#print axioms firstPortValue2_0_6

theorem firstPortKey2_0_6 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey2_0_6

theorem firstPortValue2_0_7 : firstRowOk ((2,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry25.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup25]
  decide +kernel
#print axioms firstPortValue2_0_7

theorem firstPortKey2_0_7 : decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey2_0_7

theorem firstPortValues2Part0 : firstR2Part0.all firstRowOk = true := by
  simp only [firstR2Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue2_0_0, firstPortValue2_0_1, firstPortValue2_0_2, firstPortValue2_0_3, firstPortValue2_0_4, firstPortValue2_0_5, firstPortValue2_0_6, firstPortValue2_0_7]
#print axioms firstPortValues2Part0

theorem firstPortKeys2Part0 : firstR2Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey2_0_0, firstPortKey2_0_1, firstPortKey2_0_2, firstPortKey2_0_3, firstPortKey2_0_4, firstPortKey2_0_5, firstPortKey2_0_6, firstPortKey2_0_7, True.intro⟩
#print axioms firstPortKeys2Part0

theorem firstPortValue2_1_0 : firstRowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue2_1_0

theorem firstPortKey2_1_0 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey2_1_0

theorem firstPortValue2_1_1 : firstRowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue2_1_1

theorem firstPortKey2_1_1 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey2_1_1

theorem firstPortValue2_1_2 : firstRowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue2_1_2

theorem firstPortKey2_1_2 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey2_1_2

theorem firstPortValue2_1_3 : firstRowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue2_1_3

theorem firstPortKey2_1_3 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey2_1_3

theorem firstPortValue2_1_4 : firstRowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue2_1_4

theorem firstPortKey2_1_4 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey2_1_4

theorem firstPortValue2_1_5 : firstRowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue2_1_5

theorem firstPortKey2_1_5 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey2_1_5

theorem firstPortValue2_1_6 : firstRowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue2_1_6

theorem firstPortKey2_1_6 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey2_1_6

theorem firstPortValue2_1_7 : firstRowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue2_1_7

theorem firstPortKey2_1_7 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey2_1_7

theorem firstPortValues2Part1 : firstR2Part1.all firstRowOk = true := by
  simp only [firstR2Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue2_1_0, firstPortValue2_1_1, firstPortValue2_1_2, firstPortValue2_1_3, firstPortValue2_1_4, firstPortValue2_1_5, firstPortValue2_1_6, firstPortValue2_1_7]
#print axioms firstPortValues2Part1

theorem firstPortKeys2Part1 : firstR2Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey2_1_0, firstPortKey2_1_1, firstPortKey2_1_2, firstPortKey2_1_3, firstPortKey2_1_4, firstPortKey2_1_5, firstPortKey2_1_6, firstPortKey2_1_7, True.intro⟩
#print axioms firstPortKeys2Part1

theorem firstPortValue2_2_0 : firstRowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue2_2_0

theorem firstPortKey2_2_0 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey2_2_0

theorem firstPortValue2_2_1 : firstRowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue2_2_1

theorem firstPortKey2_2_1 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey2_2_1

theorem firstPortValue2_2_2 : firstRowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue2_2_2

theorem firstPortKey2_2_2 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey2_2_2

theorem firstPortValue2_2_3 : firstRowOk ((2,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue2_2_3

theorem firstPortKey2_2_3 : decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey2_2_3

theorem firstPortValue2_2_4 : firstRowOk ((2,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue2_2_4

theorem firstPortKey2_2_4 : decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey2_2_4

theorem firstPortValue2_2_5 : firstRowOk ((2,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry57.1)
    (firstLookupBlock firstBlockCache 2) = 0) = true
  rw [firstPortBLookup57]
  decide +kernel
#print axioms firstPortValue2_2_5

theorem firstPortKey2_2_5 : decide (((2,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey2_2_5

theorem firstPortValues2Part2 : firstR2Part2.all firstRowOk = true := by
  simp only [firstR2Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue2_2_0, firstPortValue2_2_1, firstPortValue2_2_2, firstPortValue2_2_3, firstPortValue2_2_4, firstPortValue2_2_5]
#print axioms firstPortValues2Part2

theorem firstPortKeys2Part2 : firstR2Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey2_2_0, firstPortKey2_2_1, firstPortKey2_2_2, firstPortKey2_2_3, firstPortKey2_2_4, firstPortKey2_2_5, True.intro⟩
#print axioms firstPortKeys2Part2

theorem firstPortValues2 : firstR2.all firstRowOk = true := by
  simp only [firstR2, List.all_append, Bool.true_and, firstPortValues2Part0, firstPortValues2Part1, firstPortValues2Part2]
#print axioms firstPortValues2

theorem firstPortKeys2 : firstR2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2, List.all_append, Bool.true_and, firstPortKeys2Part0, firstPortKeys2Part1, firstPortKeys2Part2]
#print axioms firstPortKeys2

end Conjectures.Erdos.P931.FourThree
