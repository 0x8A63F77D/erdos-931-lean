module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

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
