module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue7_0_0 : firstRowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue7_0_0

theorem firstPortKey7_0_0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey7_0_0

theorem firstPortValue7_0_1 : firstRowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue7_0_1

theorem firstPortKey7_0_1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey7_0_1

theorem firstPortValue7_0_2 : firstRowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue7_0_2

theorem firstPortKey7_0_2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey7_0_2

theorem firstPortValue7_0_3 : firstRowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue7_0_3

theorem firstPortKey7_0_3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey7_0_3

theorem firstPortValue7_0_4 : firstRowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry4.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup4]
  decide +kernel
#print axioms firstPortValue7_0_4

theorem firstPortKey7_0_4 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey7_0_4

theorem firstPortValue7_0_5 : firstRowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry5.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup5]
  decide +kernel
#print axioms firstPortValue7_0_5

theorem firstPortKey7_0_5 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey7_0_5

theorem firstPortValue7_0_6 : firstRowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry6.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup6]
  decide +kernel
#print axioms firstPortValue7_0_6

theorem firstPortKey7_0_6 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem6)
#print axioms firstPortKey7_0_6

theorem firstPortValue7_0_7 : firstRowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue7_0_7

theorem firstPortKey7_0_7 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey7_0_7

theorem firstPortValues7Part0 : firstR7Part0.all firstRowOk = true := by
  simp only [firstR7Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_0_0, firstPortValue7_0_1, firstPortValue7_0_2, firstPortValue7_0_3, firstPortValue7_0_4, firstPortValue7_0_5, firstPortValue7_0_6, firstPortValue7_0_7]
#print axioms firstPortValues7Part0

theorem firstPortKeys7Part0 : firstR7Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_0_0, firstPortKey7_0_1, firstPortKey7_0_2, firstPortKey7_0_3, firstPortKey7_0_4, firstPortKey7_0_5, firstPortKey7_0_6, firstPortKey7_0_7, True.intro⟩
#print axioms firstPortKeys7Part0

theorem firstPortValue7_1_0 : firstRowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue7_1_0

theorem firstPortKey7_1_0 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey7_1_0

theorem firstPortValue7_1_1 : firstRowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry10.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup10]
  decide +kernel
#print axioms firstPortValue7_1_1

theorem firstPortKey7_1_1 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey7_1_1

theorem firstPortValue7_1_2 : firstRowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry11.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup11]
  decide +kernel
#print axioms firstPortValue7_1_2

theorem firstPortKey7_1_2 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey7_1_2

theorem firstPortValue7_1_3 : firstRowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry12.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup12]
  decide +kernel
#print axioms firstPortValue7_1_3

theorem firstPortKey7_1_3 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem12)
#print axioms firstPortKey7_1_3

theorem firstPortValue7_1_4 : firstRowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry14.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup14]
  decide +kernel
#print axioms firstPortValue7_1_4

theorem firstPortKey7_1_4 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey7_1_4

theorem firstPortValue7_1_5 : firstRowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry15.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup15]
  decide +kernel
#print axioms firstPortValue7_1_5

theorem firstPortKey7_1_5 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey7_1_5

theorem firstPortValue7_1_6 : firstRowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry16.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup16]
  decide +kernel
#print axioms firstPortValue7_1_6

theorem firstPortKey7_1_6 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem16)
#print axioms firstPortKey7_1_6

theorem firstPortValue7_1_7 : firstRowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry18.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup18]
  decide +kernel
#print axioms firstPortValue7_1_7

theorem firstPortKey7_1_7 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem18)
#print axioms firstPortKey7_1_7

theorem firstPortValues7Part1 : firstR7Part1.all firstRowOk = true := by
  simp only [firstR7Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_1_0, firstPortValue7_1_1, firstPortValue7_1_2, firstPortValue7_1_3, firstPortValue7_1_4, firstPortValue7_1_5, firstPortValue7_1_6, firstPortValue7_1_7]
#print axioms firstPortValues7Part1

theorem firstPortKeys7Part1 : firstR7Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_1_0, firstPortKey7_1_1, firstPortKey7_1_2, firstPortKey7_1_3, firstPortKey7_1_4, firstPortKey7_1_5, firstPortKey7_1_6, firstPortKey7_1_7, True.intro⟩
#print axioms firstPortKeys7Part1

theorem firstPortValue7_2_0 : firstRowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry20.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup20]
  decide +kernel
#print axioms firstPortValue7_2_0

theorem firstPortKey7_2_0 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem20)
#print axioms firstPortKey7_2_0

theorem firstPortValue7_2_1 : firstRowOk ((7,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry21.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup21]
  decide +kernel
#print axioms firstPortValue7_2_1

theorem firstPortKey7_2_1 : decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem21)
#print axioms firstPortKey7_2_1

theorem firstPortValue7_2_2 : firstRowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry24.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup24]
  decide +kernel
#print axioms firstPortValue7_2_2

theorem firstPortKey7_2_2 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey7_2_2

theorem firstPortValue7_2_3 : firstRowOk ((7,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry25.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup25]
  decide +kernel
#print axioms firstPortValue7_2_3

theorem firstPortKey7_2_3 : decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey7_2_3

theorem firstPortValue7_2_4 : firstRowOk ((7,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry26.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup26]
  decide +kernel
#print axioms firstPortValue7_2_4

theorem firstPortKey7_2_4 : decide (((7,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem26)
#print axioms firstPortKey7_2_4

theorem firstPortValue7_2_5 : firstRowOk ((7,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry27.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup27]
  decide +kernel
#print axioms firstPortValue7_2_5

theorem firstPortKey7_2_5 : decide (((7,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem27)
#print axioms firstPortKey7_2_5

theorem firstPortValue7_2_6 : firstRowOk ((7,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry30.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup30]
  decide +kernel
#print axioms firstPortValue7_2_6

theorem firstPortKey7_2_6 : decide (((7,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem30)
#print axioms firstPortKey7_2_6

theorem firstPortValue7_2_7 : firstRowOk ((7,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry31.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup31]
  decide +kernel
#print axioms firstPortValue7_2_7

theorem firstPortKey7_2_7 : decide (((7,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem31)
#print axioms firstPortKey7_2_7

theorem firstPortValues7Part2 : firstR7Part2.all firstRowOk = true := by
  simp only [firstR7Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_2_0, firstPortValue7_2_1, firstPortValue7_2_2, firstPortValue7_2_3, firstPortValue7_2_4, firstPortValue7_2_5, firstPortValue7_2_6, firstPortValue7_2_7]
#print axioms firstPortValues7Part2

theorem firstPortKeys7Part2 : firstR7Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_2_0, firstPortKey7_2_1, firstPortKey7_2_2, firstPortKey7_2_3, firstPortKey7_2_4, firstPortKey7_2_5, firstPortKey7_2_6, firstPortKey7_2_7, True.intro⟩
#print axioms firstPortKeys7Part2

theorem firstPortValue7_3_0 : firstRowOk ((7,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry36.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup36]
  decide +kernel
#print axioms firstPortValue7_3_0

theorem firstPortKey7_3_0 : decide (((7,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem36)
#print axioms firstPortKey7_3_0

theorem firstPortValue7_3_1 : firstRowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue7_3_1

theorem firstPortKey7_3_1 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey7_3_1

theorem firstPortValue7_3_2 : firstRowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 7) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue7_3_2

theorem firstPortKey7_3_2 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey7_3_2

theorem firstPortValues7Part3 : firstR7Part3.all firstRowOk = true := by
  simp only [firstR7Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_3_0, firstPortValue7_3_1, firstPortValue7_3_2]
#print axioms firstPortValues7Part3

theorem firstPortKeys7Part3 : firstR7Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_3_0, firstPortKey7_3_1, firstPortKey7_3_2, True.intro⟩
#print axioms firstPortKeys7Part3

theorem firstPortValues7 : firstR7.all firstRowOk = true := by
  simp only [firstR7, List.all_append, Bool.true_and, firstPortValues7Part0, firstPortValues7Part1, firstPortValues7Part2, firstPortValues7Part3]
#print axioms firstPortValues7

theorem firstPortKeys7 : firstR7.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7, List.all_append, Bool.true_and, firstPortKeys7Part0, firstPortKeys7Part1, firstPortKeys7Part2, firstPortKeys7Part3]
#print axioms firstPortKeys7

end Conjectures.Erdos.P931.FourThree
