module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue12_0_0 : firstRowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue12_0_0

theorem firstPortKey12_0_0 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey12_0_0

theorem firstPortValue12_0_1 : firstRowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue12_0_1

theorem firstPortKey12_0_1 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey12_0_1

theorem firstPortValue12_0_2 : firstRowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue12_0_2

theorem firstPortKey12_0_2 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey12_0_2

theorem firstPortValue12_0_3 : firstRowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue12_0_3

theorem firstPortKey12_0_3 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey12_0_3

theorem firstPortValue12_0_4 : firstRowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue12_0_4

theorem firstPortKey12_0_4 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey12_0_4

theorem firstPortValue12_0_5 : firstRowOk ((12,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue12_0_5

theorem firstPortKey12_0_5 : decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey12_0_5

theorem firstPortValue12_0_6 : firstRowOk ((12,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry64.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup64]
  decide +kernel
#print axioms firstPortValue12_0_6

theorem firstPortKey12_0_6 : decide (((12,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey12_0_6

theorem firstPortValue12_0_7 : firstRowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue12_0_7

theorem firstPortKey12_0_7 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey12_0_7

theorem firstPortValues12Part0 : firstR12Part0.all firstRowOk = true := by
  simp only [firstR12Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_0_0, firstPortValue12_0_1, firstPortValue12_0_2, firstPortValue12_0_3, firstPortValue12_0_4, firstPortValue12_0_5, firstPortValue12_0_6, firstPortValue12_0_7]
#print axioms firstPortValues12Part0

theorem firstPortKeys12Part0 : firstR12Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_0_0, firstPortKey12_0_1, firstPortKey12_0_2, firstPortKey12_0_3, firstPortKey12_0_4, firstPortKey12_0_5, firstPortKey12_0_6, firstPortKey12_0_7, True.intro⟩
#print axioms firstPortKeys12Part0

theorem firstPortValue12_1_0 : firstRowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue12_1_0

theorem firstPortKey12_1_0 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey12_1_0

theorem firstPortValue12_1_1 : firstRowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue12_1_1

theorem firstPortKey12_1_1 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey12_1_1

theorem firstPortValue12_1_2 : firstRowOk ((12,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue12_1_2

theorem firstPortKey12_1_2 : decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey12_1_2

theorem firstPortValue12_1_3 : firstRowOk ((12,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry65.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup65]
  decide +kernel
#print axioms firstPortValue12_1_3

theorem firstPortKey12_1_3 : decide (((12,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey12_1_3

theorem firstPortValue12_1_4 : firstRowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue12_1_4

theorem firstPortKey12_1_4 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey12_1_4

theorem firstPortValue12_1_5 : firstRowOk ((12,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue12_1_5

theorem firstPortKey12_1_5 : decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey12_1_5

theorem firstPortValue12_1_6 : firstRowOk ((12,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry66.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup66]
  decide +kernel
#print axioms firstPortValue12_1_6

theorem firstPortKey12_1_6 : decide (((12,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey12_1_6

theorem firstPortValue12_1_7 : firstRowOk ((12,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry67.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup67]
  decide +kernel
#print axioms firstPortValue12_1_7

theorem firstPortKey12_1_7 : decide (((12,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey12_1_7

theorem firstPortValues12Part1 : firstR12Part1.all firstRowOk = true := by
  simp only [firstR12Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_1_0, firstPortValue12_1_1, firstPortValue12_1_2, firstPortValue12_1_3, firstPortValue12_1_4, firstPortValue12_1_5, firstPortValue12_1_6, firstPortValue12_1_7]
#print axioms firstPortValues12Part1

theorem firstPortKeys12Part1 : firstR12Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_1_0, firstPortKey12_1_1, firstPortKey12_1_2, firstPortKey12_1_3, firstPortKey12_1_4, firstPortKey12_1_5, firstPortKey12_1_6, firstPortKey12_1_7, True.intro⟩
#print axioms firstPortKeys12Part1

theorem firstPortValue12_2_0 : firstRowOk ((12,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue12_2_0

theorem firstPortKey12_2_0 : decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey12_2_0

theorem firstPortValue12_2_1 : firstRowOk ((12,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry79.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup79]
  decide +kernel
#print axioms firstPortValue12_2_1

theorem firstPortKey12_2_1 : decide (((12,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey12_2_1

theorem firstPortValue12_2_2 : firstRowOk ((12,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue12_2_2

theorem firstPortKey12_2_2 : decide (((12,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey12_2_2

theorem firstPortValue12_2_3 : firstRowOk ((12,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue12_2_3

theorem firstPortKey12_2_3 : decide (((12,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey12_2_3

theorem firstPortValue12_2_4 : firstRowOk ((12,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue12_2_4

theorem firstPortKey12_2_4 : decide (((12,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey12_2_4

theorem firstPortValue12_2_5 : firstRowOk ((12,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry61.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup61]
  decide +kernel
#print axioms firstPortValue12_2_5

theorem firstPortKey12_2_5 : decide (((12,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey12_2_5

theorem firstPortValue12_2_6 : firstRowOk ((12,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue12_2_6

theorem firstPortKey12_2_6 : decide (((12,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey12_2_6

theorem firstPortValue12_2_7 : firstRowOk ((12,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry62.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup62]
  decide +kernel
#print axioms firstPortValue12_2_7

theorem firstPortKey12_2_7 : decide (((12,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey12_2_7

theorem firstPortValues12Part2 : firstR12Part2.all firstRowOk = true := by
  simp only [firstR12Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_2_0, firstPortValue12_2_1, firstPortValue12_2_2, firstPortValue12_2_3, firstPortValue12_2_4, firstPortValue12_2_5, firstPortValue12_2_6, firstPortValue12_2_7]
#print axioms firstPortValues12Part2

theorem firstPortKeys12Part2 : firstR12Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_2_0, firstPortKey12_2_1, firstPortKey12_2_2, firstPortKey12_2_3, firstPortKey12_2_4, firstPortKey12_2_5, firstPortKey12_2_6, firstPortKey12_2_7, True.intro⟩
#print axioms firstPortKeys12Part2

theorem firstPortValue12_3_0 : firstRowOk ((12,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry57.1)
    (firstLookupBlock firstBlockCache 12) = 0) = true
  rw [firstPortBLookup57]
  decide +kernel
#print axioms firstPortValue12_3_0

theorem firstPortKey12_3_0 : decide (((12,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey12_3_0

theorem firstPortValues12Part3 : firstR12Part3.all firstRowOk = true := by
  simp only [firstR12Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_3_0]
#print axioms firstPortValues12Part3

theorem firstPortKeys12Part3 : firstR12Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_3_0, True.intro⟩
#print axioms firstPortKeys12Part3

theorem firstPortValues12 : firstR12.all firstRowOk = true := by
  simp only [firstR12, List.all_append, Bool.true_and, firstPortValues12Part0, firstPortValues12Part1, firstPortValues12Part2, firstPortValues12Part3]
#print axioms firstPortValues12

theorem firstPortKeys12 : firstR12.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12, List.all_append, Bool.true_and, firstPortKeys12Part0, firstPortKeys12Part1, firstPortKeys12Part2, firstPortKeys12Part3]
#print axioms firstPortKeys12

end Conjectures.Erdos.P931.FourThree
