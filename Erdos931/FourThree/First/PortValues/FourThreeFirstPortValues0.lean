module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue0_0_0 : firstRowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue0_0_0

theorem firstPortKey0_0_0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey0_0_0

theorem firstPortValue0_0_1 : firstRowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue0_0_1

theorem firstPortKey0_0_1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey0_0_1

theorem firstPortValue0_0_2 : firstRowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue0_0_2

theorem firstPortKey0_0_2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey0_0_2

theorem firstPortValue0_0_3 : firstRowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue0_0_3

theorem firstPortKey0_0_3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey0_0_3

theorem firstPortValue0_0_4 : firstRowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry4.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup4]
  decide +kernel
#print axioms firstPortValue0_0_4

theorem firstPortKey0_0_4 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey0_0_4

theorem firstPortValue0_0_5 : firstRowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry5.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup5]
  decide +kernel
#print axioms firstPortValue0_0_5

theorem firstPortKey0_0_5 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey0_0_5

theorem firstPortValue0_0_6 : firstRowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry6.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup6]
  decide +kernel
#print axioms firstPortValue0_0_6

theorem firstPortKey0_0_6 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem6)
#print axioms firstPortKey0_0_6

theorem firstPortValue0_0_7 : firstRowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry7.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup7]
  decide +kernel
#print axioms firstPortValue0_0_7

theorem firstPortKey0_0_7 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem7)
#print axioms firstPortKey0_0_7

theorem firstPortValues0Part0 : firstR0Part0.all firstRowOk = true := by
  simp only [firstR0Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_0_0, firstPortValue0_0_1, firstPortValue0_0_2, firstPortValue0_0_3, firstPortValue0_0_4, firstPortValue0_0_5, firstPortValue0_0_6, firstPortValue0_0_7]
#print axioms firstPortValues0Part0

theorem firstPortKeys0Part0 : firstR0Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_0_0, firstPortKey0_0_1, firstPortKey0_0_2, firstPortKey0_0_3, firstPortKey0_0_4, firstPortKey0_0_5, firstPortKey0_0_6, firstPortKey0_0_7, True.intro⟩
#print axioms firstPortKeys0Part0

theorem firstPortValue0_1_0 : firstRowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue0_1_0

theorem firstPortKey0_1_0 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey0_1_0

theorem firstPortValue0_1_1 : firstRowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue0_1_1

theorem firstPortKey0_1_1 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey0_1_1

theorem firstPortValue0_1_2 : firstRowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry10.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup10]
  decide +kernel
#print axioms firstPortValue0_1_2

theorem firstPortKey0_1_2 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey0_1_2

theorem firstPortValue0_1_3 : firstRowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry11.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup11]
  decide +kernel
#print axioms firstPortValue0_1_3

theorem firstPortKey0_1_3 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey0_1_3

theorem firstPortValue0_1_4 : firstRowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry12.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup12]
  decide +kernel
#print axioms firstPortValue0_1_4

theorem firstPortKey0_1_4 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem12)
#print axioms firstPortKey0_1_4

theorem firstPortValue0_1_5 : firstRowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry13.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup13]
  decide +kernel
#print axioms firstPortValue0_1_5

theorem firstPortKey0_1_5 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem13)
#print axioms firstPortKey0_1_5

theorem firstPortValue0_1_6 : firstRowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry14.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup14]
  decide +kernel
#print axioms firstPortValue0_1_6

theorem firstPortKey0_1_6 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey0_1_6

theorem firstPortValue0_1_7 : firstRowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry15.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup15]
  decide +kernel
#print axioms firstPortValue0_1_7

theorem firstPortKey0_1_7 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey0_1_7

theorem firstPortValues0Part1 : firstR0Part1.all firstRowOk = true := by
  simp only [firstR0Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_1_0, firstPortValue0_1_1, firstPortValue0_1_2, firstPortValue0_1_3, firstPortValue0_1_4, firstPortValue0_1_5, firstPortValue0_1_6, firstPortValue0_1_7]
#print axioms firstPortValues0Part1

theorem firstPortKeys0Part1 : firstR0Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_1_0, firstPortKey0_1_1, firstPortKey0_1_2, firstPortKey0_1_3, firstPortKey0_1_4, firstPortKey0_1_5, firstPortKey0_1_6, firstPortKey0_1_7, True.intro⟩
#print axioms firstPortKeys0Part1

theorem firstPortValue0_2_0 : firstRowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry16.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup16]
  decide +kernel
#print axioms firstPortValue0_2_0

theorem firstPortKey0_2_0 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem16)
#print axioms firstPortKey0_2_0

theorem firstPortValue0_2_1 : firstRowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry17.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup17]
  decide +kernel
#print axioms firstPortValue0_2_1

theorem firstPortKey0_2_1 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem17)
#print axioms firstPortKey0_2_1

theorem firstPortValue0_2_2 : firstRowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry18.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup18]
  decide +kernel
#print axioms firstPortValue0_2_2

theorem firstPortKey0_2_2 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem18)
#print axioms firstPortKey0_2_2

theorem firstPortValue0_2_3 : firstRowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry19.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup19]
  decide +kernel
#print axioms firstPortValue0_2_3

theorem firstPortKey0_2_3 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem19)
#print axioms firstPortKey0_2_3

theorem firstPortValue0_2_4 : firstRowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry20.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup20]
  decide +kernel
#print axioms firstPortValue0_2_4

theorem firstPortKey0_2_4 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem20)
#print axioms firstPortKey0_2_4

theorem firstPortValue0_2_5 : firstRowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry21.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup21]
  decide +kernel
#print axioms firstPortValue0_2_5

theorem firstPortKey0_2_5 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem21)
#print axioms firstPortKey0_2_5

theorem firstPortValue0_2_6 : firstRowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry22.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup22]
  decide +kernel
#print axioms firstPortValue0_2_6

theorem firstPortKey0_2_6 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem22)
#print axioms firstPortKey0_2_6

theorem firstPortValue0_2_7 : firstRowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry23.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup23]
  decide +kernel
#print axioms firstPortValue0_2_7

theorem firstPortKey0_2_7 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem23)
#print axioms firstPortKey0_2_7

theorem firstPortValues0Part2 : firstR0Part2.all firstRowOk = true := by
  simp only [firstR0Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_2_0, firstPortValue0_2_1, firstPortValue0_2_2, firstPortValue0_2_3, firstPortValue0_2_4, firstPortValue0_2_5, firstPortValue0_2_6, firstPortValue0_2_7]
#print axioms firstPortValues0Part2

theorem firstPortKeys0Part2 : firstR0Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_2_0, firstPortKey0_2_1, firstPortKey0_2_2, firstPortKey0_2_3, firstPortKey0_2_4, firstPortKey0_2_5, firstPortKey0_2_6, firstPortKey0_2_7, True.intro⟩
#print axioms firstPortKeys0Part2

theorem firstPortValue0_3_0 : firstRowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry24.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup24]
  decide +kernel
#print axioms firstPortValue0_3_0

theorem firstPortKey0_3_0 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey0_3_0

theorem firstPortValue0_3_1 : firstRowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry25.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup25]
  decide +kernel
#print axioms firstPortValue0_3_1

theorem firstPortKey0_3_1 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey0_3_1

theorem firstPortValue0_3_2 : firstRowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry26.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup26]
  decide +kernel
#print axioms firstPortValue0_3_2

theorem firstPortKey0_3_2 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem26)
#print axioms firstPortKey0_3_2

theorem firstPortValue0_3_3 : firstRowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry27.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup27]
  decide +kernel
#print axioms firstPortValue0_3_3

theorem firstPortKey0_3_3 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem27)
#print axioms firstPortKey0_3_3

theorem firstPortValue0_3_4 : firstRowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry28.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup28]
  decide +kernel
#print axioms firstPortValue0_3_4

theorem firstPortKey0_3_4 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem28)
#print axioms firstPortKey0_3_4

theorem firstPortValue0_3_5 : firstRowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry29.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup29]
  decide +kernel
#print axioms firstPortValue0_3_5

theorem firstPortKey0_3_5 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem29)
#print axioms firstPortKey0_3_5

theorem firstPortValue0_3_6 : firstRowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry30.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup30]
  decide +kernel
#print axioms firstPortValue0_3_6

theorem firstPortKey0_3_6 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem30)
#print axioms firstPortKey0_3_6

theorem firstPortValue0_3_7 : firstRowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry31.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup31]
  decide +kernel
#print axioms firstPortValue0_3_7

theorem firstPortKey0_3_7 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem31)
#print axioms firstPortKey0_3_7

theorem firstPortValues0Part3 : firstR0Part3.all firstRowOk = true := by
  simp only [firstR0Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_3_0, firstPortValue0_3_1, firstPortValue0_3_2, firstPortValue0_3_3, firstPortValue0_3_4, firstPortValue0_3_5, firstPortValue0_3_6, firstPortValue0_3_7]
#print axioms firstPortValues0Part3

theorem firstPortKeys0Part3 : firstR0Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_3_0, firstPortKey0_3_1, firstPortKey0_3_2, firstPortKey0_3_3, firstPortKey0_3_4, firstPortKey0_3_5, firstPortKey0_3_6, firstPortKey0_3_7, True.intro⟩
#print axioms firstPortKeys0Part3

theorem firstPortValue0_4_0 : firstRowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry32.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup32]
  decide +kernel
#print axioms firstPortValue0_4_0

theorem firstPortKey0_4_0 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem32)
#print axioms firstPortKey0_4_0

theorem firstPortValue0_4_1 : firstRowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry33.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup33]
  decide +kernel
#print axioms firstPortValue0_4_1

theorem firstPortKey0_4_1 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem33)
#print axioms firstPortKey0_4_1

theorem firstPortValue0_4_2 : firstRowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry34.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup34]
  decide +kernel
#print axioms firstPortValue0_4_2

theorem firstPortKey0_4_2 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem34)
#print axioms firstPortKey0_4_2

theorem firstPortValue0_4_3 : firstRowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry35.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup35]
  decide +kernel
#print axioms firstPortValue0_4_3

theorem firstPortKey0_4_3 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem35)
#print axioms firstPortKey0_4_3

theorem firstPortValue0_4_4 : firstRowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry36.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup36]
  decide +kernel
#print axioms firstPortValue0_4_4

theorem firstPortKey0_4_4 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem36)
#print axioms firstPortKey0_4_4

theorem firstPortValue0_4_5 : firstRowOk ((0,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry37.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup37]
  decide +kernel
#print axioms firstPortValue0_4_5

theorem firstPortKey0_4_5 : decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem37)
#print axioms firstPortKey0_4_5

theorem firstPortValue0_4_6 : firstRowOk ((0,⟨1,0,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry38.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup38]
  decide +kernel
#print axioms firstPortValue0_4_6

theorem firstPortKey0_4_6 : decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem38)
#print axioms firstPortKey0_4_6

theorem firstPortValue0_4_7 : firstRowOk ((0,⟨1,0,3,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry39.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup39]
  decide +kernel
#print axioms firstPortValue0_4_7

theorem firstPortKey0_4_7 : decide (((0,⟨1,0,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem39)
#print axioms firstPortKey0_4_7

theorem firstPortValues0Part4 : firstR0Part4.all firstRowOk = true := by
  simp only [firstR0Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_4_0, firstPortValue0_4_1, firstPortValue0_4_2, firstPortValue0_4_3, firstPortValue0_4_4, firstPortValue0_4_5, firstPortValue0_4_6, firstPortValue0_4_7]
#print axioms firstPortValues0Part4

theorem firstPortKeys0Part4 : firstR0Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_4_0, firstPortKey0_4_1, firstPortKey0_4_2, firstPortKey0_4_3, firstPortKey0_4_4, firstPortKey0_4_5, firstPortKey0_4_6, firstPortKey0_4_7, True.intro⟩
#print axioms firstPortKeys0Part4

theorem firstPortValue0_5_0 : firstRowOk ((0,⟨1,0,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry40.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup40]
  decide +kernel
#print axioms firstPortValue0_5_0

theorem firstPortKey0_5_0 : decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem40)
#print axioms firstPortKey0_5_0

theorem firstPortValue0_5_1 : firstRowOk ((0,⟨1,0,3,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry41.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup41]
  decide +kernel
#print axioms firstPortValue0_5_1

theorem firstPortKey0_5_1 : decide (((0,⟨1,0,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem41)
#print axioms firstPortKey0_5_1

theorem firstPortValue0_5_2 : firstRowOk ((0,⟨1,0,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry42.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup42]
  decide +kernel
#print axioms firstPortValue0_5_2

theorem firstPortKey0_5_2 : decide (((0,⟨1,0,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem42)
#print axioms firstPortKey0_5_2

theorem firstPortValue0_5_3 : firstRowOk ((0,⟨1,0,4,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry43.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup43]
  decide +kernel
#print axioms firstPortValue0_5_3

theorem firstPortKey0_5_3 : decide (((0,⟨1,0,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem43)
#print axioms firstPortKey0_5_3

theorem firstPortValue0_5_4 : firstRowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue0_5_4

theorem firstPortKey0_5_4 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey0_5_4

theorem firstPortValue0_5_5 : firstRowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue0_5_5

theorem firstPortKey0_5_5 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey0_5_5

theorem firstPortValue0_5_6 : firstRowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue0_5_6

theorem firstPortKey0_5_6 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey0_5_6

theorem firstPortValue0_5_7 : firstRowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue0_5_7

theorem firstPortKey0_5_7 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey0_5_7

theorem firstPortValues0Part5 : firstR0Part5.all firstRowOk = true := by
  simp only [firstR0Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_5_0, firstPortValue0_5_1, firstPortValue0_5_2, firstPortValue0_5_3, firstPortValue0_5_4, firstPortValue0_5_5, firstPortValue0_5_6, firstPortValue0_5_7]
#print axioms firstPortValues0Part5

theorem firstPortKeys0Part5 : firstR0Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_5_0, firstPortKey0_5_1, firstPortKey0_5_2, firstPortKey0_5_3, firstPortKey0_5_4, firstPortKey0_5_5, firstPortKey0_5_6, firstPortKey0_5_7, True.intro⟩
#print axioms firstPortKeys0Part5

theorem firstPortValue0_6_0 : firstRowOk ((0,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 0) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue0_6_0

theorem firstPortKey0_6_0 : decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey0_6_0

theorem firstPortValues0Part6 : firstR0Part6.all firstRowOk = true := by
  simp only [firstR0Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_6_0]
#print axioms firstPortValues0Part6

theorem firstPortKeys0Part6 : firstR0Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_6_0, True.intro⟩
#print axioms firstPortKeys0Part6

theorem firstPortValues0 : firstR0.all firstRowOk = true := by
  simp only [firstR0, List.all_append, Bool.true_and, firstPortValues0Part0, firstPortValues0Part1, firstPortValues0Part2, firstPortValues0Part3, firstPortValues0Part4, firstPortValues0Part5, firstPortValues0Part6]
#print axioms firstPortValues0

theorem firstPortKeys0 : firstR0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0, List.all_append, Bool.true_and, firstPortKeys0Part0, firstPortKeys0Part1, firstPortKeys0Part2, firstPortKeys0Part3, firstPortKeys0Part4, firstPortKeys0Part5, firstPortKeys0Part6]
#print axioms firstPortKeys0

end Conjectures.Erdos.P931.FourThree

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

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue3_0_0 : firstRowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue3_0_0

theorem firstPortKey3_0_0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey3_0_0

theorem firstPortValue3_0_1 : firstRowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue3_0_1

theorem firstPortKey3_0_1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey3_0_1

theorem firstPortValue3_0_2 : firstRowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue3_0_2

theorem firstPortKey3_0_2 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey3_0_2

theorem firstPortValue3_0_3 : firstRowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue3_0_3

theorem firstPortKey3_0_3 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey3_0_3

theorem firstPortValue3_0_4 : firstRowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue3_0_4

theorem firstPortKey3_0_4 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey3_0_4

theorem firstPortValue3_0_5 : firstRowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue3_0_5

theorem firstPortKey3_0_5 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey3_0_5

theorem firstPortValue3_0_6 : firstRowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue3_0_6

theorem firstPortKey3_0_6 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey3_0_6

theorem firstPortValue3_0_7 : firstRowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue3_0_7

theorem firstPortKey3_0_7 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey3_0_7

theorem firstPortValues3Part0 : firstR3Part0.all firstRowOk = true := by
  simp only [firstR3Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue3_0_0, firstPortValue3_0_1, firstPortValue3_0_2, firstPortValue3_0_3, firstPortValue3_0_4, firstPortValue3_0_5, firstPortValue3_0_6, firstPortValue3_0_7]
#print axioms firstPortValues3Part0

theorem firstPortKeys3Part0 : firstR3Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey3_0_0, firstPortKey3_0_1, firstPortKey3_0_2, firstPortKey3_0_3, firstPortKey3_0_4, firstPortKey3_0_5, firstPortKey3_0_6, firstPortKey3_0_7, True.intro⟩
#print axioms firstPortKeys3Part0

theorem firstPortValue3_1_0 : firstRowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue3_1_0

theorem firstPortKey3_1_0 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey3_1_0

theorem firstPortValue3_1_1 : firstRowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue3_1_1

theorem firstPortKey3_1_1 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey3_1_1

theorem firstPortValue3_1_2 : firstRowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue3_1_2

theorem firstPortKey3_1_2 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey3_1_2

theorem firstPortValue3_1_3 : firstRowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue3_1_3

theorem firstPortKey3_1_3 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey3_1_3

theorem firstPortValue3_1_4 : firstRowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue3_1_4

theorem firstPortKey3_1_4 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey3_1_4

theorem firstPortValue3_1_5 : firstRowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue3_1_5

theorem firstPortKey3_1_5 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey3_1_5

theorem firstPortValue3_1_6 : firstRowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue3_1_6

theorem firstPortKey3_1_6 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey3_1_6

theorem firstPortValue3_1_7 : firstRowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue3_1_7

theorem firstPortKey3_1_7 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey3_1_7

theorem firstPortValues3Part1 : firstR3Part1.all firstRowOk = true := by
  simp only [firstR3Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue3_1_0, firstPortValue3_1_1, firstPortValue3_1_2, firstPortValue3_1_3, firstPortValue3_1_4, firstPortValue3_1_5, firstPortValue3_1_6, firstPortValue3_1_7]
#print axioms firstPortValues3Part1

theorem firstPortKeys3Part1 : firstR3Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey3_1_0, firstPortKey3_1_1, firstPortKey3_1_2, firstPortKey3_1_3, firstPortKey3_1_4, firstPortKey3_1_5, firstPortKey3_1_6, firstPortKey3_1_7, True.intro⟩
#print axioms firstPortKeys3Part1

theorem firstPortValue3_2_0 : firstRowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue3_2_0

theorem firstPortKey3_2_0 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey3_2_0

theorem firstPortValue3_2_1 : firstRowOk ((3,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry61.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup61]
  decide +kernel
#print axioms firstPortValue3_2_1

theorem firstPortKey3_2_1 : decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey3_2_1

theorem firstPortValue3_2_2 : firstRowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue3_2_2

theorem firstPortKey3_2_2 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey3_2_2

theorem firstPortValue3_2_3 : firstRowOk ((3,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry62.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup62]
  decide +kernel
#print axioms firstPortValue3_2_3

theorem firstPortKey3_2_3 : decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey3_2_3

theorem firstPortValue3_2_4 : firstRowOk ((3,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry57.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup57]
  decide +kernel
#print axioms firstPortValue3_2_4

theorem firstPortKey3_2_4 : decide (((3,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey3_2_4

theorem firstPortValue3_2_5 : firstRowOk ((3,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry63.1)
    (firstLookupBlock firstBlockCache 3) = 0) = true
  rw [firstPortBLookup63]
  decide +kernel
#print axioms firstPortValue3_2_5

theorem firstPortKey3_2_5 : decide (((3,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey3_2_5

theorem firstPortValues3Part2 : firstR3Part2.all firstRowOk = true := by
  simp only [firstR3Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue3_2_0, firstPortValue3_2_1, firstPortValue3_2_2, firstPortValue3_2_3, firstPortValue3_2_4, firstPortValue3_2_5]
#print axioms firstPortValues3Part2

theorem firstPortKeys3Part2 : firstR3Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey3_2_0, firstPortKey3_2_1, firstPortKey3_2_2, firstPortKey3_2_3, firstPortKey3_2_4, firstPortKey3_2_5, True.intro⟩
#print axioms firstPortKeys3Part2

theorem firstPortValues3 : firstR3.all firstRowOk = true := by
  simp only [firstR3, List.all_append, Bool.true_and, firstPortValues3Part0, firstPortValues3Part1, firstPortValues3Part2]
#print axioms firstPortValues3

theorem firstPortKeys3 : firstR3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3, List.all_append, Bool.true_and, firstPortKeys3Part0, firstPortKeys3Part1, firstPortKeys3Part2]
#print axioms firstPortKeys3

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue4_0_0 : firstRowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue4_0_0

theorem firstPortKey4_0_0 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey4_0_0

theorem firstPortValue4_0_1 : firstRowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue4_0_1

theorem firstPortKey4_0_1 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey4_0_1

theorem firstPortValue4_0_2 : firstRowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue4_0_2

theorem firstPortKey4_0_2 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey4_0_2

theorem firstPortValue4_0_3 : firstRowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue4_0_3

theorem firstPortKey4_0_3 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey4_0_3

theorem firstPortValue4_0_4 : firstRowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue4_0_4

theorem firstPortKey4_0_4 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey4_0_4

theorem firstPortValue4_0_5 : firstRowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue4_0_5

theorem firstPortKey4_0_5 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey4_0_5

theorem firstPortValue4_0_6 : firstRowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry64.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup64]
  decide +kernel
#print axioms firstPortValue4_0_6

theorem firstPortKey4_0_6 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey4_0_6

theorem firstPortValue4_0_7 : firstRowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue4_0_7

theorem firstPortKey4_0_7 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey4_0_7

theorem firstPortValues4Part0 : firstR4Part0.all firstRowOk = true := by
  simp only [firstR4Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_0_0, firstPortValue4_0_1, firstPortValue4_0_2, firstPortValue4_0_3, firstPortValue4_0_4, firstPortValue4_0_5, firstPortValue4_0_6, firstPortValue4_0_7]
#print axioms firstPortValues4Part0

theorem firstPortKeys4Part0 : firstR4Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_0_0, firstPortKey4_0_1, firstPortKey4_0_2, firstPortKey4_0_3, firstPortKey4_0_4, firstPortKey4_0_5, firstPortKey4_0_6, firstPortKey4_0_7, True.intro⟩
#print axioms firstPortKeys4Part0

theorem firstPortValue4_1_0 : firstRowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue4_1_0

theorem firstPortKey4_1_0 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey4_1_0

theorem firstPortValue4_1_1 : firstRowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue4_1_1

theorem firstPortKey4_1_1 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey4_1_1

theorem firstPortValue4_1_2 : firstRowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue4_1_2

theorem firstPortKey4_1_2 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey4_1_2

theorem firstPortValue4_1_3 : firstRowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry65.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup65]
  decide +kernel
#print axioms firstPortValue4_1_3

theorem firstPortKey4_1_3 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey4_1_3

theorem firstPortValue4_1_4 : firstRowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue4_1_4

theorem firstPortKey4_1_4 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey4_1_4

theorem firstPortValue4_1_5 : firstRowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue4_1_5

theorem firstPortKey4_1_5 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey4_1_5

theorem firstPortValue4_1_6 : firstRowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry66.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup66]
  decide +kernel
#print axioms firstPortValue4_1_6

theorem firstPortKey4_1_6 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey4_1_6

theorem firstPortValue4_1_7 : firstRowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry67.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup67]
  decide +kernel
#print axioms firstPortValue4_1_7

theorem firstPortKey4_1_7 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey4_1_7

theorem firstPortValues4Part1 : firstR4Part1.all firstRowOk = true := by
  simp only [firstR4Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_1_0, firstPortValue4_1_1, firstPortValue4_1_2, firstPortValue4_1_3, firstPortValue4_1_4, firstPortValue4_1_5, firstPortValue4_1_6, firstPortValue4_1_7]
#print axioms firstPortValues4Part1

theorem firstPortKeys4Part1 : firstR4Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_1_0, firstPortKey4_1_1, firstPortKey4_1_2, firstPortKey4_1_3, firstPortKey4_1_4, firstPortKey4_1_5, firstPortKey4_1_6, firstPortKey4_1_7, True.intro⟩
#print axioms firstPortKeys4Part1

theorem firstPortValue4_2_0 : firstRowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue4_2_0

theorem firstPortKey4_2_0 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey4_2_0

theorem firstPortValue4_2_1 : firstRowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue4_2_1

theorem firstPortKey4_2_1 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey4_2_1

theorem firstPortValue4_2_2 : firstRowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue4_2_2

theorem firstPortKey4_2_2 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey4_2_2

theorem firstPortValue4_2_3 : firstRowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue4_2_3

theorem firstPortKey4_2_3 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey4_2_3

theorem firstPortValue4_2_4 : firstRowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry61.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup61]
  decide +kernel
#print axioms firstPortValue4_2_4

theorem firstPortKey4_2_4 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey4_2_4

theorem firstPortValue4_2_5 : firstRowOk ((4,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry69.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup69]
  decide +kernel
#print axioms firstPortValue4_2_5

theorem firstPortKey4_2_5 : decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey4_2_5

theorem firstPortValue4_2_6 : firstRowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue4_2_6

theorem firstPortKey4_2_6 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey4_2_6

theorem firstPortValue4_2_7 : firstRowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry62.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup62]
  decide +kernel
#print axioms firstPortValue4_2_7

theorem firstPortKey4_2_7 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey4_2_7

theorem firstPortValues4Part2 : firstR4Part2.all firstRowOk = true := by
  simp only [firstR4Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_2_0, firstPortValue4_2_1, firstPortValue4_2_2, firstPortValue4_2_3, firstPortValue4_2_4, firstPortValue4_2_5, firstPortValue4_2_6, firstPortValue4_2_7]
#print axioms firstPortValues4Part2

theorem firstPortKeys4Part2 : firstR4Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_2_0, firstPortKey4_2_1, firstPortKey4_2_2, firstPortKey4_2_3, firstPortKey4_2_4, firstPortKey4_2_5, firstPortKey4_2_6, firstPortKey4_2_7, True.intro⟩
#print axioms firstPortKeys4Part2

theorem firstPortValue4_3_0 : firstRowOk ((4,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry70.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup70]
  decide +kernel
#print axioms firstPortValue4_3_0

theorem firstPortKey4_3_0 : decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey4_3_0

theorem firstPortValue4_3_1 : firstRowOk ((4,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry71.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup71]
  decide +kernel
#print axioms firstPortValue4_3_1

theorem firstPortKey4_3_1 : decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey4_3_1

theorem firstPortValue4_3_2 : firstRowOk ((4,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry57.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup57]
  decide +kernel
#print axioms firstPortValue4_3_2

theorem firstPortKey4_3_2 : decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey4_3_2

theorem firstPortValue4_3_3 : firstRowOk ((4,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry63.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup63]
  decide +kernel
#print axioms firstPortValue4_3_3

theorem firstPortKey4_3_3 : decide (((4,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey4_3_3

theorem firstPortValue4_3_4 : firstRowOk ((4,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry72.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup72]
  decide +kernel
#print axioms firstPortValue4_3_4

theorem firstPortKey4_3_4 : decide (((4,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem72)
#print axioms firstPortKey4_3_4

theorem firstPortValue4_3_5 : firstRowOk ((4,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry73.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup73]
  decide +kernel
#print axioms firstPortValue4_3_5

theorem firstPortKey4_3_5 : decide (((4,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem73)
#print axioms firstPortKey4_3_5

theorem firstPortValue4_3_6 : firstRowOk ((4,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry74.1)
    (firstLookupBlock firstBlockCache 4) = 0) = true
  rw [firstPortBLookup74]
  decide +kernel
#print axioms firstPortValue4_3_6

theorem firstPortKey4_3_6 : decide (((4,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem74)
#print axioms firstPortKey4_3_6

theorem firstPortValues4Part3 : firstR4Part3.all firstRowOk = true := by
  simp only [firstR4Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_3_0, firstPortValue4_3_1, firstPortValue4_3_2, firstPortValue4_3_3, firstPortValue4_3_4, firstPortValue4_3_5, firstPortValue4_3_6]
#print axioms firstPortValues4Part3

theorem firstPortKeys4Part3 : firstR4Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_3_0, firstPortKey4_3_1, firstPortKey4_3_2, firstPortKey4_3_3, firstPortKey4_3_4, firstPortKey4_3_5, firstPortKey4_3_6, True.intro⟩
#print axioms firstPortKeys4Part3

theorem firstPortValues4 : firstR4.all firstRowOk = true := by
  simp only [firstR4, List.all_append, Bool.true_and, firstPortValues4Part0, firstPortValues4Part1, firstPortValues4Part2, firstPortValues4Part3]
#print axioms firstPortValues4

theorem firstPortKeys4 : firstR4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4, List.all_append, Bool.true_and, firstPortKeys4Part0, firstPortKeys4Part1, firstPortKeys4Part2, firstPortKeys4Part3]
#print axioms firstPortKeys4

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue5_0_0 : firstRowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue5_0_0

theorem firstPortKey5_0_0 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey5_0_0

theorem firstPortValue5_0_1 : firstRowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue5_0_1

theorem firstPortKey5_0_1 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey5_0_1

theorem firstPortValue5_0_2 : firstRowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue5_0_2

theorem firstPortKey5_0_2 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey5_0_2

theorem firstPortValue5_0_3 : firstRowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue5_0_3

theorem firstPortKey5_0_3 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey5_0_3

theorem firstPortValue5_0_4 : firstRowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue5_0_4

theorem firstPortKey5_0_4 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey5_0_4

theorem firstPortValue5_0_5 : firstRowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue5_0_5

theorem firstPortKey5_0_5 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey5_0_5

theorem firstPortValue5_0_6 : firstRowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry64.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup64]
  decide +kernel
#print axioms firstPortValue5_0_6

theorem firstPortKey5_0_6 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey5_0_6

theorem firstPortValue5_0_7 : firstRowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry75.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup75]
  decide +kernel
#print axioms firstPortValue5_0_7

theorem firstPortKey5_0_7 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem75)
#print axioms firstPortKey5_0_7

theorem firstPortValues5Part0 : firstR5Part0.all firstRowOk = true := by
  simp only [firstR5Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_0_0, firstPortValue5_0_1, firstPortValue5_0_2, firstPortValue5_0_3, firstPortValue5_0_4, firstPortValue5_0_5, firstPortValue5_0_6, firstPortValue5_0_7]
#print axioms firstPortValues5Part0

theorem firstPortKeys5Part0 : firstR5Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_0_0, firstPortKey5_0_1, firstPortKey5_0_2, firstPortKey5_0_3, firstPortKey5_0_4, firstPortKey5_0_5, firstPortKey5_0_6, firstPortKey5_0_7, True.intro⟩
#print axioms firstPortKeys5Part0

theorem firstPortValue5_1_0 : firstRowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue5_1_0

theorem firstPortKey5_1_0 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey5_1_0

theorem firstPortValue5_1_1 : firstRowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue5_1_1

theorem firstPortKey5_1_1 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey5_1_1

theorem firstPortValue5_1_2 : firstRowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue5_1_2

theorem firstPortKey5_1_2 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey5_1_2

theorem firstPortValue5_1_3 : firstRowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue5_1_3

theorem firstPortKey5_1_3 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey5_1_3

theorem firstPortValue5_1_4 : firstRowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry65.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup65]
  decide +kernel
#print axioms firstPortValue5_1_4

theorem firstPortKey5_1_4 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey5_1_4

theorem firstPortValue5_1_5 : firstRowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry76.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup76]
  decide +kernel
#print axioms firstPortValue5_1_5

theorem firstPortKey5_1_5 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem76)
#print axioms firstPortKey5_1_5

theorem firstPortValue5_1_6 : firstRowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue5_1_6

theorem firstPortKey5_1_6 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey5_1_6

theorem firstPortValue5_1_7 : firstRowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue5_1_7

theorem firstPortKey5_1_7 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey5_1_7

theorem firstPortValues5Part1 : firstR5Part1.all firstRowOk = true := by
  simp only [firstR5Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_1_0, firstPortValue5_1_1, firstPortValue5_1_2, firstPortValue5_1_3, firstPortValue5_1_4, firstPortValue5_1_5, firstPortValue5_1_6, firstPortValue5_1_7]
#print axioms firstPortValues5Part1

theorem firstPortKeys5Part1 : firstR5Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_1_0, firstPortKey5_1_1, firstPortKey5_1_2, firstPortKey5_1_3, firstPortKey5_1_4, firstPortKey5_1_5, firstPortKey5_1_6, firstPortKey5_1_7, True.intro⟩
#print axioms firstPortKeys5Part1

theorem firstPortValue5_2_0 : firstRowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry66.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup66]
  decide +kernel
#print axioms firstPortValue5_2_0

theorem firstPortKey5_2_0 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey5_2_0

theorem firstPortValue5_2_1 : firstRowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry77.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup77]
  decide +kernel
#print axioms firstPortValue5_2_1

theorem firstPortKey5_2_1 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem77)
#print axioms firstPortKey5_2_1

theorem firstPortValue5_2_2 : firstRowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry67.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup67]
  decide +kernel
#print axioms firstPortValue5_2_2

theorem firstPortKey5_2_2 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey5_2_2

theorem firstPortValue5_2_3 : firstRowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry78.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup78]
  decide +kernel
#print axioms firstPortValue5_2_3

theorem firstPortKey5_2_3 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem78)
#print axioms firstPortKey5_2_3

theorem firstPortValue5_2_4 : firstRowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue5_2_4

theorem firstPortKey5_2_4 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey5_2_4

theorem firstPortValue5_2_5 : firstRowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry79.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup79]
  decide +kernel
#print axioms firstPortValue5_2_5

theorem firstPortKey5_2_5 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey5_2_5

theorem firstPortValue5_2_6 : firstRowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry80.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup80]
  decide +kernel
#print axioms firstPortValue5_2_6

theorem firstPortKey5_2_6 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey5_2_6

theorem firstPortValue5_2_7 : firstRowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry81.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup81]
  decide +kernel
#print axioms firstPortValue5_2_7

theorem firstPortKey5_2_7 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey5_2_7

theorem firstPortValues5Part2 : firstR5Part2.all firstRowOk = true := by
  simp only [firstR5Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_2_0, firstPortValue5_2_1, firstPortValue5_2_2, firstPortValue5_2_3, firstPortValue5_2_4, firstPortValue5_2_5, firstPortValue5_2_6, firstPortValue5_2_7]
#print axioms firstPortValues5Part2

theorem firstPortKeys5Part2 : firstR5Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_2_0, firstPortKey5_2_1, firstPortKey5_2_2, firstPortKey5_2_3, firstPortKey5_2_4, firstPortKey5_2_5, firstPortKey5_2_6, firstPortKey5_2_7, True.intro⟩
#print axioms firstPortKeys5Part2

theorem firstPortValue5_3_0 : firstRowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue5_3_0

theorem firstPortKey5_3_0 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey5_3_0

theorem firstPortValue5_3_1 : firstRowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue5_3_1

theorem firstPortKey5_3_1 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey5_3_1

theorem firstPortValue5_3_2 : firstRowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue5_3_2

theorem firstPortKey5_3_2 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey5_3_2

theorem firstPortValue5_3_3 : firstRowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry61.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup61]
  decide +kernel
#print axioms firstPortValue5_3_3

theorem firstPortKey5_3_3 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey5_3_3

theorem firstPortValue5_3_4 : firstRowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry69.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup69]
  decide +kernel
#print axioms firstPortValue5_3_4

theorem firstPortKey5_3_4 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey5_3_4

theorem firstPortValue5_3_5 : firstRowOk ((5,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry82.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup82]
  decide +kernel
#print axioms firstPortValue5_3_5

theorem firstPortKey5_3_5 : decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem82)
#print axioms firstPortKey5_3_5

theorem firstPortValue5_3_6 : firstRowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue5_3_6

theorem firstPortKey5_3_6 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey5_3_6

theorem firstPortValue5_3_7 : firstRowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry62.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup62]
  decide +kernel
#print axioms firstPortValue5_3_7

theorem firstPortKey5_3_7 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey5_3_7

theorem firstPortValues5Part3 : firstR5Part3.all firstRowOk = true := by
  simp only [firstR5Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_3_0, firstPortValue5_3_1, firstPortValue5_3_2, firstPortValue5_3_3, firstPortValue5_3_4, firstPortValue5_3_5, firstPortValue5_3_6, firstPortValue5_3_7]
#print axioms firstPortValues5Part3

theorem firstPortKeys5Part3 : firstR5Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_3_0, firstPortKey5_3_1, firstPortKey5_3_2, firstPortKey5_3_3, firstPortKey5_3_4, firstPortKey5_3_5, firstPortKey5_3_6, firstPortKey5_3_7, True.intro⟩
#print axioms firstPortKeys5Part3

theorem firstPortValue5_4_0 : firstRowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry70.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup70]
  decide +kernel
#print axioms firstPortValue5_4_0

theorem firstPortKey5_4_0 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey5_4_0

theorem firstPortValue5_4_1 : firstRowOk ((5,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry83.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup83]
  decide +kernel
#print axioms firstPortValue5_4_1

theorem firstPortKey5_4_1 : decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem83)
#print axioms firstPortKey5_4_1

theorem firstPortValue5_4_2 : firstRowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry71.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup71]
  decide +kernel
#print axioms firstPortValue5_4_2

theorem firstPortKey5_4_2 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey5_4_2

theorem firstPortValue5_4_3 : firstRowOk ((5,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry84.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup84]
  decide +kernel
#print axioms firstPortValue5_4_3

theorem firstPortKey5_4_3 : decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem84)
#print axioms firstPortKey5_4_3

theorem firstPortValue5_4_4 : firstRowOk ((5,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry57.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup57]
  decide +kernel
#print axioms firstPortValue5_4_4

theorem firstPortKey5_4_4 : decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey5_4_4

theorem firstPortValue5_4_5 : firstRowOk ((5,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry63.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup63]
  decide +kernel
#print axioms firstPortValue5_4_5

theorem firstPortKey5_4_5 : decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey5_4_5

theorem firstPortValue5_4_6 : firstRowOk ((5,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry72.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup72]
  decide +kernel
#print axioms firstPortValue5_4_6

theorem firstPortKey5_4_6 : decide (((5,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem72)
#print axioms firstPortKey5_4_6

theorem firstPortValue5_4_7 : firstRowOk ((5,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry85.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup85]
  decide +kernel
#print axioms firstPortValue5_4_7

theorem firstPortKey5_4_7 : decide (((5,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem85)
#print axioms firstPortKey5_4_7

theorem firstPortValues5Part4 : firstR5Part4.all firstRowOk = true := by
  simp only [firstR5Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_4_0, firstPortValue5_4_1, firstPortValue5_4_2, firstPortValue5_4_3, firstPortValue5_4_4, firstPortValue5_4_5, firstPortValue5_4_6, firstPortValue5_4_7]
#print axioms firstPortValues5Part4

theorem firstPortKeys5Part4 : firstR5Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_4_0, firstPortKey5_4_1, firstPortKey5_4_2, firstPortKey5_4_3, firstPortKey5_4_4, firstPortKey5_4_5, firstPortKey5_4_6, firstPortKey5_4_7, True.intro⟩
#print axioms firstPortKeys5Part4

theorem firstPortValue5_5_0 : firstRowOk ((5,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry73.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup73]
  decide +kernel
#print axioms firstPortValue5_5_0

theorem firstPortKey5_5_0 : decide (((5,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem73)
#print axioms firstPortKey5_5_0

theorem firstPortValue5_5_1 : firstRowOk ((5,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry86.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup86]
  decide +kernel
#print axioms firstPortValue5_5_1

theorem firstPortKey5_5_1 : decide (((5,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem86)
#print axioms firstPortKey5_5_1

theorem firstPortValue5_5_2 : firstRowOk ((5,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry74.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup74]
  decide +kernel
#print axioms firstPortValue5_5_2

theorem firstPortKey5_5_2 : decide (((5,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem74)
#print axioms firstPortKey5_5_2

theorem firstPortValue5_5_3 : firstRowOk ((5,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry87.1)
    (firstLookupBlock firstBlockCache 5) = 0) = true
  rw [firstPortBLookup87]
  decide +kernel
#print axioms firstPortValue5_5_3

theorem firstPortKey5_5_3 : decide (((5,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem87)
#print axioms firstPortKey5_5_3

theorem firstPortValues5Part5 : firstR5Part5.all firstRowOk = true := by
  simp only [firstR5Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_5_0, firstPortValue5_5_1, firstPortValue5_5_2, firstPortValue5_5_3]
#print axioms firstPortValues5Part5

theorem firstPortKeys5Part5 : firstR5Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_5_0, firstPortKey5_5_1, firstPortKey5_5_2, firstPortKey5_5_3, True.intro⟩
#print axioms firstPortKeys5Part5

theorem firstPortValues5 : firstR5.all firstRowOk = true := by
  simp only [firstR5, List.all_append, Bool.true_and, firstPortValues5Part0, firstPortValues5Part1, firstPortValues5Part2, firstPortValues5Part3, firstPortValues5Part4, firstPortValues5Part5]
#print axioms firstPortValues5

theorem firstPortKeys5 : firstR5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5, List.all_append, Bool.true_and, firstPortKeys5Part0, firstPortKeys5Part1, firstPortKeys5Part2, firstPortKeys5Part3, firstPortKeys5Part4, firstPortKeys5Part5]
#print axioms firstPortKeys5

end Conjectures.Erdos.P931.FourThree
