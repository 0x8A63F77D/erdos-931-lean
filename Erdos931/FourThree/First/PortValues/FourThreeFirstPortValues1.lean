module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue1_0_0 : firstRowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue1_0_0

theorem firstPortKey1_0_0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey1_0_0

theorem firstPortValue1_0_1 : firstRowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue1_0_1

theorem firstPortKey1_0_1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey1_0_1

theorem firstPortValue1_0_2 : firstRowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue1_0_2

theorem firstPortKey1_0_2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey1_0_2

theorem firstPortValue1_0_3 : firstRowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue1_0_3

theorem firstPortKey1_0_3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey1_0_3

theorem firstPortValue1_0_4 : firstRowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry4.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup4]
  decide +kernel
#print axioms firstPortValue1_0_4

theorem firstPortKey1_0_4 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey1_0_4

theorem firstPortValue1_0_5 : firstRowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry5.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup5]
  decide +kernel
#print axioms firstPortValue1_0_5

theorem firstPortKey1_0_5 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey1_0_5

theorem firstPortValue1_0_6 : firstRowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue1_0_6

theorem firstPortKey1_0_6 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey1_0_6

theorem firstPortValue1_0_7 : firstRowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue1_0_7

theorem firstPortKey1_0_7 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey1_0_7

theorem firstPortValues1Part0 : firstR1Part0.all firstRowOk = true := by
  simp only [firstR1Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_0_0, firstPortValue1_0_1, firstPortValue1_0_2, firstPortValue1_0_3, firstPortValue1_0_4, firstPortValue1_0_5, firstPortValue1_0_6, firstPortValue1_0_7]
#print axioms firstPortValues1Part0

theorem firstPortKeys1Part0 : firstR1Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_0_0, firstPortKey1_0_1, firstPortKey1_0_2, firstPortKey1_0_3, firstPortKey1_0_4, firstPortKey1_0_5, firstPortKey1_0_6, firstPortKey1_0_7, True.intro⟩
#print axioms firstPortKeys1Part0

theorem firstPortValue1_1_0 : firstRowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry10.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup10]
  decide +kernel
#print axioms firstPortValue1_1_0

theorem firstPortKey1_1_0 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey1_1_0

theorem firstPortValue1_1_1 : firstRowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry11.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup11]
  decide +kernel
#print axioms firstPortValue1_1_1

theorem firstPortKey1_1_1 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey1_1_1

theorem firstPortValue1_1_2 : firstRowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry14.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup14]
  decide +kernel
#print axioms firstPortValue1_1_2

theorem firstPortKey1_1_2 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey1_1_2

theorem firstPortValue1_1_3 : firstRowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry15.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup15]
  decide +kernel
#print axioms firstPortValue1_1_3

theorem firstPortKey1_1_3 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey1_1_3

theorem firstPortValue1_1_4 : firstRowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry24.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup24]
  decide +kernel
#print axioms firstPortValue1_1_4

theorem firstPortKey1_1_4 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey1_1_4

theorem firstPortValue1_1_5 : firstRowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry25.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup25]
  decide +kernel
#print axioms firstPortValue1_1_5

theorem firstPortKey1_1_5 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey1_1_5

theorem firstPortValue1_1_6 : firstRowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry26.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup26]
  decide +kernel
#print axioms firstPortValue1_1_6

theorem firstPortKey1_1_6 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem26)
#print axioms firstPortKey1_1_6

theorem firstPortValue1_1_7 : firstRowOk ((1,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry27.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup27]
  decide +kernel
#print axioms firstPortValue1_1_7

theorem firstPortKey1_1_7 : decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem27)
#print axioms firstPortKey1_1_7

theorem firstPortValues1Part1 : firstR1Part1.all firstRowOk = true := by
  simp only [firstR1Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_1_0, firstPortValue1_1_1, firstPortValue1_1_2, firstPortValue1_1_3, firstPortValue1_1_4, firstPortValue1_1_5, firstPortValue1_1_6, firstPortValue1_1_7]
#print axioms firstPortValues1Part1

theorem firstPortKeys1Part1 : firstR1Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_1_0, firstPortKey1_1_1, firstPortKey1_1_2, firstPortKey1_1_3, firstPortKey1_1_4, firstPortKey1_1_5, firstPortKey1_1_6, firstPortKey1_1_7, True.intro⟩
#print axioms firstPortKeys1Part1

theorem firstPortValue1_2_0 : firstRowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry30.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup30]
  decide +kernel
#print axioms firstPortValue1_2_0

theorem firstPortKey1_2_0 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem30)
#print axioms firstPortKey1_2_0

theorem firstPortValue1_2_1 : firstRowOk ((1,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry31.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup31]
  decide +kernel
#print axioms firstPortValue1_2_1

theorem firstPortKey1_2_1 : decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem31)
#print axioms firstPortKey1_2_1

theorem firstPortValue1_2_2 : firstRowOk ((1,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry36.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup36]
  decide +kernel
#print axioms firstPortValue1_2_2

theorem firstPortKey1_2_2 : decide (((1,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem36)
#print axioms firstPortKey1_2_2

theorem firstPortValue1_2_3 : firstRowOk ((1,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry37.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup37]
  decide +kernel
#print axioms firstPortValue1_2_3

theorem firstPortKey1_2_3 : decide (((1,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem37)
#print axioms firstPortKey1_2_3

theorem firstPortValue1_2_4 : firstRowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue1_2_4

theorem firstPortKey1_2_4 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey1_2_4

theorem firstPortValue1_2_5 : firstRowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue1_2_5

theorem firstPortKey1_2_5 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey1_2_5

theorem firstPortValue1_2_6 : firstRowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue1_2_6

theorem firstPortKey1_2_6 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey1_2_6

theorem firstPortValue1_2_7 : firstRowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue1_2_7

theorem firstPortKey1_2_7 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey1_2_7

theorem firstPortValues1Part2 : firstR1Part2.all firstRowOk = true := by
  simp only [firstR1Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_2_0, firstPortValue1_2_1, firstPortValue1_2_2, firstPortValue1_2_3, firstPortValue1_2_4, firstPortValue1_2_5, firstPortValue1_2_6, firstPortValue1_2_7]
#print axioms firstPortValues1Part2

theorem firstPortKeys1Part2 : firstR1Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_2_0, firstPortKey1_2_1, firstPortKey1_2_2, firstPortKey1_2_3, firstPortKey1_2_4, firstPortKey1_2_5, firstPortKey1_2_6, firstPortKey1_2_7, True.intro⟩
#print axioms firstPortKeys1Part2

theorem firstPortValue1_3_0 : firstRowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue1_3_0

theorem firstPortKey1_3_0 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey1_3_0

theorem firstPortValue1_3_1 : firstRowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue1_3_1

theorem firstPortKey1_3_1 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey1_3_1

theorem firstPortValue1_3_2 : firstRowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue1_3_2

theorem firstPortKey1_3_2 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey1_3_2

theorem firstPortValue1_3_3 : firstRowOk ((1,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 1) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue1_3_3

theorem firstPortKey1_3_3 : decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey1_3_3

theorem firstPortValues1Part3 : firstR1Part3.all firstRowOk = true := by
  simp only [firstR1Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_3_0, firstPortValue1_3_1, firstPortValue1_3_2, firstPortValue1_3_3]
#print axioms firstPortValues1Part3

theorem firstPortKeys1Part3 : firstR1Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_3_0, firstPortKey1_3_1, firstPortKey1_3_2, firstPortKey1_3_3, True.intro⟩
#print axioms firstPortKeys1Part3

theorem firstPortValues1 : firstR1.all firstRowOk = true := by
  simp only [firstR1, List.all_append, Bool.true_and, firstPortValues1Part0, firstPortValues1Part1, firstPortValues1Part2, firstPortValues1Part3]
#print axioms firstPortValues1

theorem firstPortKeys1 : firstR1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1, List.all_append, Bool.true_and, firstPortKeys1Part0, firstPortKeys1Part1, firstPortKeys1Part2, firstPortKeys1Part3]
#print axioms firstPortKeys1

end Conjectures.Erdos.P931.FourThree
