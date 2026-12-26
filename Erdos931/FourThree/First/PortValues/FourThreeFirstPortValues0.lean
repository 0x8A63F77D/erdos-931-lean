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
