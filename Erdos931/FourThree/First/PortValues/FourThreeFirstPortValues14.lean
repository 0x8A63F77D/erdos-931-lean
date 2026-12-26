module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue14_0_0 : firstRowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue14_0_0

theorem firstPortKey14_0_0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey14_0_0

theorem firstPortValue14_0_1 : firstRowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue14_0_1

theorem firstPortKey14_0_1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey14_0_1

theorem firstPortValue14_0_2 : firstRowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue14_0_2

theorem firstPortKey14_0_2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey14_0_2

theorem firstPortValue14_0_3 : firstRowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue14_0_3

theorem firstPortKey14_0_3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey14_0_3

theorem firstPortValue14_0_4 : firstRowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry4.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup4]
  decide +kernel
#print axioms firstPortValue14_0_4

theorem firstPortKey14_0_4 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey14_0_4

theorem firstPortValue14_0_5 : firstRowOk ((14,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry5.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup5]
  decide +kernel
#print axioms firstPortValue14_0_5

theorem firstPortKey14_0_5 : decide (((14,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey14_0_5

theorem firstPortValue14_0_6 : firstRowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue14_0_6

theorem firstPortKey14_0_6 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey14_0_6

theorem firstPortValue14_0_7 : firstRowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue14_0_7

theorem firstPortKey14_0_7 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey14_0_7

theorem firstPortValues14Part0 : firstR14Part0.all firstRowOk = true := by
  simp only [firstR14Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue14_0_0, firstPortValue14_0_1, firstPortValue14_0_2, firstPortValue14_0_3, firstPortValue14_0_4, firstPortValue14_0_5, firstPortValue14_0_6, firstPortValue14_0_7]
#print axioms firstPortValues14Part0

theorem firstPortKeys14Part0 : firstR14Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR14Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey14_0_0, firstPortKey14_0_1, firstPortKey14_0_2, firstPortKey14_0_3, firstPortKey14_0_4, firstPortKey14_0_5, firstPortKey14_0_6, firstPortKey14_0_7, True.intro⟩
#print axioms firstPortKeys14Part0

theorem firstPortValue14_1_0 : firstRowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry10.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup10]
  decide +kernel
#print axioms firstPortValue14_1_0

theorem firstPortKey14_1_0 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey14_1_0

theorem firstPortValue14_1_1 : firstRowOk ((14,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry11.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup11]
  decide +kernel
#print axioms firstPortValue14_1_1

theorem firstPortKey14_1_1 : decide (((14,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey14_1_1

theorem firstPortValue14_1_2 : firstRowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry14.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup14]
  decide +kernel
#print axioms firstPortValue14_1_2

theorem firstPortKey14_1_2 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey14_1_2

theorem firstPortValue14_1_3 : firstRowOk ((14,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry15.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup15]
  decide +kernel
#print axioms firstPortValue14_1_3

theorem firstPortKey14_1_3 : decide (((14,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey14_1_3

theorem firstPortValue14_1_4 : firstRowOk ((14,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry20.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup20]
  decide +kernel
#print axioms firstPortValue14_1_4

theorem firstPortKey14_1_4 : decide (((14,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem20)
#print axioms firstPortKey14_1_4

theorem firstPortValue14_1_5 : firstRowOk ((14,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry24.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup24]
  decide +kernel
#print axioms firstPortValue14_1_5

theorem firstPortKey14_1_5 : decide (((14,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey14_1_5

theorem firstPortValue14_1_6 : firstRowOk ((14,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry25.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup25]
  decide +kernel
#print axioms firstPortValue14_1_6

theorem firstPortKey14_1_6 : decide (((14,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey14_1_6

theorem firstPortValue14_1_7 : firstRowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 14) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue14_1_7

theorem firstPortKey14_1_7 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey14_1_7

theorem firstPortValues14Part1 : firstR14Part1.all firstRowOk = true := by
  simp only [firstR14Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue14_1_0, firstPortValue14_1_1, firstPortValue14_1_2, firstPortValue14_1_3, firstPortValue14_1_4, firstPortValue14_1_5, firstPortValue14_1_6, firstPortValue14_1_7]
#print axioms firstPortValues14Part1

theorem firstPortKeys14Part1 : firstR14Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR14Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey14_1_0, firstPortKey14_1_1, firstPortKey14_1_2, firstPortKey14_1_3, firstPortKey14_1_4, firstPortKey14_1_5, firstPortKey14_1_6, firstPortKey14_1_7, True.intro⟩
#print axioms firstPortKeys14Part1

theorem firstPortValues14 : firstR14.all firstRowOk = true := by
  simp only [firstR14, List.all_append, Bool.true_and, firstPortValues14Part0, firstPortValues14Part1]
#print axioms firstPortValues14

theorem firstPortKeys14 : firstR14.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR14, List.all_append, Bool.true_and, firstPortKeys14Part0, firstPortKeys14Part1]
#print axioms firstPortKeys14

end Conjectures.Erdos.P931.FourThree
