module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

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
