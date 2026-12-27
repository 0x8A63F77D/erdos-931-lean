module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue6_0_0 : firstRowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue6_0_0

theorem firstPortKey6_0_0 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey6_0_0

theorem firstPortValue6_0_1 : firstRowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue6_0_1

theorem firstPortKey6_0_1 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey6_0_1

theorem firstPortValue6_0_2 : firstRowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue6_0_2

theorem firstPortKey6_0_2 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey6_0_2

theorem firstPortValue6_0_3 : firstRowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue6_0_3

theorem firstPortKey6_0_3 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey6_0_3

theorem firstPortValue6_0_4 : firstRowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue6_0_4

theorem firstPortKey6_0_4 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey6_0_4

theorem firstPortValue6_0_5 : firstRowOk ((6,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue6_0_5

theorem firstPortKey6_0_5 : decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey6_0_5

theorem firstPortValue6_0_6 : firstRowOk ((6,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry64.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup64]
  decide +kernel
#print axioms firstPortValue6_0_6

theorem firstPortKey6_0_6 : decide (((6,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey6_0_6

theorem firstPortValue6_0_7 : firstRowOk ((6,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry75.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup75]
  decide +kernel
#print axioms firstPortValue6_0_7

theorem firstPortKey6_0_7 : decide (((6,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem75)
#print axioms firstPortKey6_0_7

theorem firstPortValues6Part0 : firstR6Part0.all firstRowOk = true := by
  simp only [firstR6Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_0_0, firstPortValue6_0_1, firstPortValue6_0_2, firstPortValue6_0_3, firstPortValue6_0_4, firstPortValue6_0_5, firstPortValue6_0_6, firstPortValue6_0_7]
#print axioms firstPortValues6Part0

theorem firstPortKeys6Part0 : firstR6Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_0_0, firstPortKey6_0_1, firstPortKey6_0_2, firstPortKey6_0_3, firstPortKey6_0_4, firstPortKey6_0_5, firstPortKey6_0_6, firstPortKey6_0_7, True.intro⟩
#print axioms firstPortKeys6Part0

theorem firstPortValue6_1_0 : firstRowOk ((6,⟨1,1,1,1,8,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry88.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup88]
  decide +kernel
#print axioms firstPortValue6_1_0

theorem firstPortKey6_1_0 : decide (((6,⟨1,1,1,1,8,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem88)
#print axioms firstPortKey6_1_0

theorem firstPortValue6_1_1 : firstRowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue6_1_1

theorem firstPortKey6_1_1 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey6_1_1

theorem firstPortValue6_1_2 : firstRowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue6_1_2

theorem firstPortKey6_1_2 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey6_1_2

theorem firstPortValue6_1_3 : firstRowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue6_1_3

theorem firstPortKey6_1_3 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey6_1_3

theorem firstPortValue6_1_4 : firstRowOk ((6,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue6_1_4

theorem firstPortKey6_1_4 : decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey6_1_4

theorem firstPortValue6_1_5 : firstRowOk ((6,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry65.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup65]
  decide +kernel
#print axioms firstPortValue6_1_5

theorem firstPortKey6_1_5 : decide (((6,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey6_1_5

theorem firstPortValue6_1_6 : firstRowOk ((6,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry76.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup76]
  decide +kernel
#print axioms firstPortValue6_1_6

theorem firstPortKey6_1_6 : decide (((6,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem76)
#print axioms firstPortKey6_1_6

theorem firstPortValue6_1_7 : firstRowOk ((6,⟨1,1,1,1,6,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry89.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup89]
  decide +kernel
#print axioms firstPortValue6_1_7

theorem firstPortKey6_1_7 : decide (((6,⟨1,1,1,1,6,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem89)
#print axioms firstPortKey6_1_7

theorem firstPortValues6Part1 : firstR6Part1.all firstRowOk = true := by
  simp only [firstR6Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_1_0, firstPortValue6_1_1, firstPortValue6_1_2, firstPortValue6_1_3, firstPortValue6_1_4, firstPortValue6_1_5, firstPortValue6_1_6, firstPortValue6_1_7]
#print axioms firstPortValues6Part1

theorem firstPortKeys6Part1 : firstR6Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_1_0, firstPortKey6_1_1, firstPortKey6_1_2, firstPortKey6_1_3, firstPortKey6_1_4, firstPortKey6_1_5, firstPortKey6_1_6, firstPortKey6_1_7, True.intro⟩
#print axioms firstPortKeys6Part1

theorem firstPortValue6_2_0 : firstRowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue6_2_0

theorem firstPortKey6_2_0 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey6_2_0

theorem firstPortValue6_2_1 : firstRowOk ((6,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue6_2_1

theorem firstPortKey6_2_1 : decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey6_2_1

theorem firstPortValue6_2_2 : firstRowOk ((6,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry66.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup66]
  decide +kernel
#print axioms firstPortValue6_2_2

theorem firstPortKey6_2_2 : decide (((6,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey6_2_2

theorem firstPortValue6_2_3 : firstRowOk ((6,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry77.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup77]
  decide +kernel
#print axioms firstPortValue6_2_3

theorem firstPortKey6_2_3 : decide (((6,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem77)
#print axioms firstPortKey6_2_3

theorem firstPortValue6_2_4 : firstRowOk ((6,⟨1,1,1,1,4,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry90.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup90]
  decide +kernel
#print axioms firstPortValue6_2_4

theorem firstPortKey6_2_4 : decide (((6,⟨1,1,1,1,4,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem90)
#print axioms firstPortKey6_2_4

theorem firstPortValue6_2_5 : firstRowOk ((6,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry67.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup67]
  decide +kernel
#print axioms firstPortValue6_2_5

theorem firstPortKey6_2_5 : decide (((6,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey6_2_5

theorem firstPortValue6_2_6 : firstRowOk ((6,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry78.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup78]
  decide +kernel
#print axioms firstPortValue6_2_6

theorem firstPortKey6_2_6 : decide (((6,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem78)
#print axioms firstPortKey6_2_6

theorem firstPortValue6_2_7 : firstRowOk ((6,⟨1,1,1,1,2,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry91.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup91]
  decide +kernel
#print axioms firstPortValue6_2_7

theorem firstPortKey6_2_7 : decide (((6,⟨1,1,1,1,2,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem91)
#print axioms firstPortKey6_2_7

theorem firstPortValues6Part2 : firstR6Part2.all firstRowOk = true := by
  simp only [firstR6Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_2_0, firstPortValue6_2_1, firstPortValue6_2_2, firstPortValue6_2_3, firstPortValue6_2_4, firstPortValue6_2_5, firstPortValue6_2_6, firstPortValue6_2_7]
#print axioms firstPortValues6Part2

theorem firstPortKeys6Part2 : firstR6Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_2_0, firstPortKey6_2_1, firstPortKey6_2_2, firstPortKey6_2_3, firstPortKey6_2_4, firstPortKey6_2_5, firstPortKey6_2_6, firstPortKey6_2_7, True.intro⟩
#print axioms firstPortKeys6Part2

theorem firstPortValue6_3_0 : firstRowOk ((6,⟨1,1,1,1,0,4⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry92.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup92]
  decide +kernel
#print axioms firstPortValue6_3_0

theorem firstPortKey6_3_0 : decide (((6,⟨1,1,1,1,0,4⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem92)
#print axioms firstPortKey6_3_0

theorem firstPortValue6_3_1 : firstRowOk ((6,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue6_3_1

theorem firstPortKey6_3_1 : decide (((6,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey6_3_1

theorem firstPortValue6_3_2 : firstRowOk ((6,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry79.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup79]
  decide +kernel
#print axioms firstPortValue6_3_2

theorem firstPortKey6_3_2 : decide (((6,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey6_3_2

theorem firstPortValue6_3_3 : firstRowOk ((6,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry80.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup80]
  decide +kernel
#print axioms firstPortValue6_3_3

theorem firstPortKey6_3_3 : decide (((6,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey6_3_3

theorem firstPortValue6_3_4 : firstRowOk ((6,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry93.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup93]
  decide +kernel
#print axioms firstPortValue6_3_4

theorem firstPortKey6_3_4 : decide (((6,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem93)
#print axioms firstPortKey6_3_4

theorem firstPortValue6_3_5 : firstRowOk ((6,⟨1,1,1,2,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry94.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup94]
  decide +kernel
#print axioms firstPortValue6_3_5

theorem firstPortKey6_3_5 : decide (((6,⟨1,1,1,2,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem94)
#print axioms firstPortKey6_3_5

theorem firstPortValue6_3_6 : firstRowOk ((6,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry81.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup81]
  decide +kernel
#print axioms firstPortValue6_3_6

theorem firstPortKey6_3_6 : decide (((6,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey6_3_6

theorem firstPortValue6_3_7 : firstRowOk ((6,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry95.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup95]
  decide +kernel
#print axioms firstPortValue6_3_7

theorem firstPortKey6_3_7 : decide (((6,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem95)
#print axioms firstPortKey6_3_7

theorem firstPortValues6Part3 : firstR6Part3.all firstRowOk = true := by
  simp only [firstR6Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_3_0, firstPortValue6_3_1, firstPortValue6_3_2, firstPortValue6_3_3, firstPortValue6_3_4, firstPortValue6_3_5, firstPortValue6_3_6, firstPortValue6_3_7]
#print axioms firstPortValues6Part3

theorem firstPortKeys6Part3 : firstR6Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_3_0, firstPortKey6_3_1, firstPortKey6_3_2, firstPortKey6_3_3, firstPortKey6_3_4, firstPortKey6_3_5, firstPortKey6_3_6, firstPortKey6_3_7, True.intro⟩
#print axioms firstPortKeys6Part3

theorem firstPortValue6_4_0 : firstRowOk ((6,⟨1,1,1,2,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry96.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup96]
  decide +kernel
#print axioms firstPortValue6_4_0

theorem firstPortKey6_4_0 : decide (((6,⟨1,1,1,2,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem96)
#print axioms firstPortKey6_4_0

theorem firstPortValue6_4_1 : firstRowOk ((6,⟨1,1,1,2,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry97.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup97]
  decide +kernel
#print axioms firstPortValue6_4_1

theorem firstPortKey6_4_1 : decide (((6,⟨1,1,1,2,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem97)
#print axioms firstPortKey6_4_1

theorem firstPortValue6_4_2 : firstRowOk ((6,⟨1,1,1,3,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry98.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup98]
  decide +kernel
#print axioms firstPortValue6_4_2

theorem firstPortKey6_4_2 : decide (((6,⟨1,1,1,3,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem98)
#print axioms firstPortKey6_4_2

theorem firstPortValue6_4_3 : firstRowOk ((6,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue6_4_3

theorem firstPortKey6_4_3 : decide (((6,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey6_4_3

theorem firstPortValue6_4_4 : firstRowOk ((6,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue6_4_4

theorem firstPortKey6_4_4 : decide (((6,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey6_4_4

theorem firstPortValue6_4_5 : firstRowOk ((6,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue6_4_5

theorem firstPortKey6_4_5 : decide (((6,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey6_4_5

theorem firstPortValue6_4_6 : firstRowOk ((6,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry61.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup61]
  decide +kernel
#print axioms firstPortValue6_4_6

theorem firstPortKey6_4_6 : decide (((6,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey6_4_6

theorem firstPortValue6_4_7 : firstRowOk ((6,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry69.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup69]
  decide +kernel
#print axioms firstPortValue6_4_7

theorem firstPortKey6_4_7 : decide (((6,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey6_4_7

theorem firstPortValues6Part4 : firstR6Part4.all firstRowOk = true := by
  simp only [firstR6Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_4_0, firstPortValue6_4_1, firstPortValue6_4_2, firstPortValue6_4_3, firstPortValue6_4_4, firstPortValue6_4_5, firstPortValue6_4_6, firstPortValue6_4_7]
#print axioms firstPortValues6Part4

theorem firstPortKeys6Part4 : firstR6Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_4_0, firstPortKey6_4_1, firstPortKey6_4_2, firstPortKey6_4_3, firstPortKey6_4_4, firstPortKey6_4_5, firstPortKey6_4_6, firstPortKey6_4_7, True.intro⟩
#print axioms firstPortKeys6Part4

theorem firstPortValue6_5_0 : firstRowOk ((6,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry82.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup82]
  decide +kernel
#print axioms firstPortValue6_5_0

theorem firstPortKey6_5_0 : decide (((6,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem82)
#print axioms firstPortKey6_5_0

theorem firstPortValue6_5_1 : firstRowOk ((6,⟨1,1,2,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry99.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup99]
  decide +kernel
#print axioms firstPortValue6_5_1

theorem firstPortKey6_5_1 : decide (((6,⟨1,1,2,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem99)
#print axioms firstPortKey6_5_1

theorem firstPortValue6_5_2 : firstRowOk ((6,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue6_5_2

theorem firstPortKey6_5_2 : decide (((6,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey6_5_2

theorem firstPortValue6_5_3 : firstRowOk ((6,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry62.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup62]
  decide +kernel
#print axioms firstPortValue6_5_3

theorem firstPortKey6_5_3 : decide (((6,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey6_5_3

theorem firstPortValue6_5_4 : firstRowOk ((6,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry70.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup70]
  decide +kernel
#print axioms firstPortValue6_5_4

theorem firstPortKey6_5_4 : decide (((6,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey6_5_4

theorem firstPortValue6_5_5 : firstRowOk ((6,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry83.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup83]
  decide +kernel
#print axioms firstPortValue6_5_5

theorem firstPortKey6_5_5 : decide (((6,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem83)
#print axioms firstPortKey6_5_5

theorem firstPortValue6_5_6 : firstRowOk ((6,⟨1,1,2,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry100.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup100]
  decide +kernel
#print axioms firstPortValue6_5_6

theorem firstPortKey6_5_6 : decide (((6,⟨1,1,2,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem100)
#print axioms firstPortKey6_5_6

theorem firstPortValue6_5_7 : firstRowOk ((6,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry71.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup71]
  decide +kernel
#print axioms firstPortValue6_5_7

theorem firstPortKey6_5_7 : decide (((6,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey6_5_7

theorem firstPortValues6Part5 : firstR6Part5.all firstRowOk = true := by
  simp only [firstR6Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_5_0, firstPortValue6_5_1, firstPortValue6_5_2, firstPortValue6_5_3, firstPortValue6_5_4, firstPortValue6_5_5, firstPortValue6_5_6, firstPortValue6_5_7]
#print axioms firstPortValues6Part5

theorem firstPortKeys6Part5 : firstR6Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_5_0, firstPortKey6_5_1, firstPortKey6_5_2, firstPortKey6_5_3, firstPortKey6_5_4, firstPortKey6_5_5, firstPortKey6_5_6, firstPortKey6_5_7, True.intro⟩
#print axioms firstPortKeys6Part5

theorem firstPortValue6_6_0 : firstRowOk ((6,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry84.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup84]
  decide +kernel
#print axioms firstPortValue6_6_0

theorem firstPortKey6_6_0 : decide (((6,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem84)
#print axioms firstPortKey6_6_0

theorem firstPortValue6_6_1 : firstRowOk ((6,⟨1,1,2,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry101.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup101]
  decide +kernel
#print axioms firstPortValue6_6_1

theorem firstPortKey6_6_1 : decide (((6,⟨1,1,2,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem101)
#print axioms firstPortKey6_6_1

theorem firstPortValue6_6_2 : firstRowOk ((6,⟨1,1,2,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry102.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup102]
  decide +kernel
#print axioms firstPortValue6_6_2

theorem firstPortKey6_6_2 : decide (((6,⟨1,1,2,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem102)
#print axioms firstPortKey6_6_2

theorem firstPortValue6_6_3 : firstRowOk ((6,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry57.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup57]
  decide +kernel
#print axioms firstPortValue6_6_3

theorem firstPortKey6_6_3 : decide (((6,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey6_6_3

theorem firstPortValue6_6_4 : firstRowOk ((6,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry63.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup63]
  decide +kernel
#print axioms firstPortValue6_6_4

theorem firstPortKey6_6_4 : decide (((6,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey6_6_4

theorem firstPortValue6_6_5 : firstRowOk ((6,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry72.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup72]
  decide +kernel
#print axioms firstPortValue6_6_5

theorem firstPortKey6_6_5 : decide (((6,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem72)
#print axioms firstPortKey6_6_5

theorem firstPortValue6_6_6 : firstRowOk ((6,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry85.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup85]
  decide +kernel
#print axioms firstPortValue6_6_6

theorem firstPortKey6_6_6 : decide (((6,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem85)
#print axioms firstPortKey6_6_6

theorem firstPortValue6_6_7 : firstRowOk ((6,⟨1,1,3,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry103.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup103]
  decide +kernel
#print axioms firstPortValue6_6_7

theorem firstPortKey6_6_7 : decide (((6,⟨1,1,3,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem103)
#print axioms firstPortKey6_6_7

theorem firstPortValues6Part6 : firstR6Part6.all firstRowOk = true := by
  simp only [firstR6Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_6_0, firstPortValue6_6_1, firstPortValue6_6_2, firstPortValue6_6_3, firstPortValue6_6_4, firstPortValue6_6_5, firstPortValue6_6_6, firstPortValue6_6_7]
#print axioms firstPortValues6Part6

theorem firstPortKeys6Part6 : firstR6Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_6_0, firstPortKey6_6_1, firstPortKey6_6_2, firstPortKey6_6_3, firstPortKey6_6_4, firstPortKey6_6_5, firstPortKey6_6_6, firstPortKey6_6_7, True.intro⟩
#print axioms firstPortKeys6Part6

theorem firstPortValue6_7_0 : firstRowOk ((6,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry73.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup73]
  decide +kernel
#print axioms firstPortValue6_7_0

theorem firstPortKey6_7_0 : decide (((6,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem73)
#print axioms firstPortKey6_7_0

theorem firstPortValue6_7_1 : firstRowOk ((6,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry86.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup86]
  decide +kernel
#print axioms firstPortValue6_7_1

theorem firstPortKey6_7_1 : decide (((6,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem86)
#print axioms firstPortKey6_7_1

theorem firstPortValue6_7_2 : firstRowOk ((6,⟨1,1,3,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry104.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup104]
  decide +kernel
#print axioms firstPortValue6_7_2

theorem firstPortKey6_7_2 : decide (((6,⟨1,1,3,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem104)
#print axioms firstPortKey6_7_2

theorem firstPortValue6_7_3 : firstRowOk ((6,⟨1,1,3,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry105.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup105]
  decide +kernel
#print axioms firstPortValue6_7_3

theorem firstPortKey6_7_3 : decide (((6,⟨1,1,3,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem105)
#print axioms firstPortKey6_7_3

theorem firstPortValue6_7_4 : firstRowOk ((6,⟨1,1,3,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry106.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup106]
  decide +kernel
#print axioms firstPortValue6_7_4

theorem firstPortKey6_7_4 : decide (((6,⟨1,1,3,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem106)
#print axioms firstPortKey6_7_4

theorem firstPortValue6_7_5 : firstRowOk ((6,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry74.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup74]
  decide +kernel
#print axioms firstPortValue6_7_5

theorem firstPortKey6_7_5 : decide (((6,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem74)
#print axioms firstPortKey6_7_5

theorem firstPortValue6_7_6 : firstRowOk ((6,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry87.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup87]
  decide +kernel
#print axioms firstPortValue6_7_6

theorem firstPortKey6_7_6 : decide (((6,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem87)
#print axioms firstPortKey6_7_6

theorem firstPortValue6_7_7 : firstRowOk ((6,⟨1,1,4,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry107.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup107]
  decide +kernel
#print axioms firstPortValue6_7_7

theorem firstPortKey6_7_7 : decide (((6,⟨1,1,4,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem107)
#print axioms firstPortKey6_7_7

theorem firstPortValues6Part7 : firstR6Part7.all firstRowOk = true := by
  simp only [firstR6Part7, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_7_0, firstPortValue6_7_1, firstPortValue6_7_2, firstPortValue6_7_3, firstPortValue6_7_4, firstPortValue6_7_5, firstPortValue6_7_6, firstPortValue6_7_7]
#print axioms firstPortValues6Part7

theorem firstPortKeys6Part7 : firstR6Part7.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_7_0, firstPortKey6_7_1, firstPortKey6_7_2, firstPortKey6_7_3, firstPortKey6_7_4, firstPortKey6_7_5, firstPortKey6_7_6, firstPortKey6_7_7, True.intro⟩
#print axioms firstPortKeys6Part7

theorem firstPortValue6_8_0 : firstRowOk ((6,⟨1,1,4,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry108.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup108]
  decide +kernel
#print axioms firstPortValue6_8_0

theorem firstPortKey6_8_0 : decide (((6,⟨1,1,4,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem108)
#print axioms firstPortKey6_8_0

theorem firstPortValue6_8_1 : firstRowOk ((6,⟨1,1,5,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry109.1)
    (firstLookupBlock firstBlockCache 6) = 0) = true
  rw [firstPortBLookup109]
  decide +kernel
#print axioms firstPortValue6_8_1

theorem firstPortKey6_8_1 : decide (((6,⟨1,1,5,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem109)
#print axioms firstPortKey6_8_1

theorem firstPortValues6Part8 : firstR6Part8.all firstRowOk = true := by
  simp only [firstR6Part8, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_8_0, firstPortValue6_8_1]
#print axioms firstPortValues6Part8

theorem firstPortKeys6Part8 : firstR6Part8.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_8_0, firstPortKey6_8_1, True.intro⟩
#print axioms firstPortKeys6Part8

theorem firstPortValues6 : firstR6.all firstRowOk = true := by
  simp only [firstR6, List.all_append, Bool.true_and, firstPortValues6Part0, firstPortValues6Part1, firstPortValues6Part2, firstPortValues6Part3, firstPortValues6Part4, firstPortValues6Part5, firstPortValues6Part6, firstPortValues6Part7, firstPortValues6Part8]
#print axioms firstPortValues6

theorem firstPortKeys6 : firstR6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6, List.all_append, Bool.true_and, firstPortKeys6Part0, firstPortKeys6Part1, firstPortKeys6Part2, firstPortKeys6Part3, firstPortKeys6Part4, firstPortKeys6Part5, firstPortKeys6Part6, firstPortKeys6Part7, firstPortKeys6Part8]
#print axioms firstPortKeys6

end Conjectures.Erdos.P931.FourThree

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

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue9_0_0 : firstRowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue9_0_0

theorem firstPortKey9_0_0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey9_0_0

theorem firstPortValue9_0_1 : firstRowOk ((9,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue9_0_1

theorem firstPortKey9_0_1 : decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey9_0_1

theorem firstPortValue9_0_2 : firstRowOk ((9,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue9_0_2

theorem firstPortKey9_0_2 : decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey9_0_2

theorem firstPortValue9_0_3 : firstRowOk ((9,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue9_0_3

theorem firstPortKey9_0_3 : decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey9_0_3

theorem firstPortValue9_0_4 : firstRowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue9_0_4

theorem firstPortKey9_0_4 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey9_0_4

theorem firstPortValue9_0_5 : firstRowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue9_0_5

theorem firstPortKey9_0_5 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey9_0_5

theorem firstPortValue9_0_6 : firstRowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue9_0_6

theorem firstPortKey9_0_6 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey9_0_6

theorem firstPortValue9_0_7 : firstRowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue9_0_7

theorem firstPortKey9_0_7 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey9_0_7

theorem firstPortValues9Part0 : firstR9Part0.all firstRowOk = true := by
  simp only [firstR9Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue9_0_0, firstPortValue9_0_1, firstPortValue9_0_2, firstPortValue9_0_3, firstPortValue9_0_4, firstPortValue9_0_5, firstPortValue9_0_6, firstPortValue9_0_7]
#print axioms firstPortValues9Part0

theorem firstPortKeys9Part0 : firstR9Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR9Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey9_0_0, firstPortKey9_0_1, firstPortKey9_0_2, firstPortKey9_0_3, firstPortKey9_0_4, firstPortKey9_0_5, firstPortKey9_0_6, firstPortKey9_0_7, True.intro⟩
#print axioms firstPortKeys9Part0

theorem firstPortValue9_1_0 : firstRowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue9_1_0

theorem firstPortKey9_1_0 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey9_1_0

theorem firstPortValue9_1_1 : firstRowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue9_1_1

theorem firstPortKey9_1_1 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey9_1_1

theorem firstPortValue9_1_2 : firstRowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 9) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue9_1_2

theorem firstPortKey9_1_2 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey9_1_2

theorem firstPortValues9Part1 : firstR9Part1.all firstRowOk = true := by
  simp only [firstR9Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue9_1_0, firstPortValue9_1_1, firstPortValue9_1_2]
#print axioms firstPortValues9Part1

theorem firstPortKeys9Part1 : firstR9Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR9Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey9_1_0, firstPortKey9_1_1, firstPortKey9_1_2, True.intro⟩
#print axioms firstPortKeys9Part1

theorem firstPortValues9 : firstR9.all firstRowOk = true := by
  simp only [firstR9, List.all_append, Bool.true_and, firstPortValues9Part0, firstPortValues9Part1]
#print axioms firstPortValues9

theorem firstPortKeys9 : firstR9.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR9, List.all_append, Bool.true_and, firstPortKeys9Part0, firstPortKeys9Part1]
#print axioms firstPortKeys9

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue10_0_0 : firstRowOk ((10,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue10_0_0

theorem firstPortKey10_0_0 : decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey10_0_0

theorem firstPortValue10_0_1 : firstRowOk ((10,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue10_0_1

theorem firstPortKey10_0_1 : decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey10_0_1

theorem firstPortValue10_0_2 : firstRowOk ((10,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue10_0_2

theorem firstPortKey10_0_2 : decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey10_0_2

theorem firstPortValue10_0_3 : firstRowOk ((10,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue10_0_3

theorem firstPortKey10_0_3 : decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey10_0_3

theorem firstPortValue10_0_4 : firstRowOk ((10,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue10_0_4

theorem firstPortKey10_0_4 : decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey10_0_4

theorem firstPortValue10_0_5 : firstRowOk ((10,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue10_0_5

theorem firstPortKey10_0_5 : decide (((10,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey10_0_5

theorem firstPortValue10_0_6 : firstRowOk ((10,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue10_0_6

theorem firstPortKey10_0_6 : decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey10_0_6

theorem firstPortValue10_0_7 : firstRowOk ((10,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue10_0_7

theorem firstPortKey10_0_7 : decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey10_0_7

theorem firstPortValues10Part0 : firstR10Part0.all firstRowOk = true := by
  simp only [firstR10Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue10_0_0, firstPortValue10_0_1, firstPortValue10_0_2, firstPortValue10_0_3, firstPortValue10_0_4, firstPortValue10_0_5, firstPortValue10_0_6, firstPortValue10_0_7]
#print axioms firstPortValues10Part0

theorem firstPortKeys10Part0 : firstR10Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey10_0_0, firstPortKey10_0_1, firstPortKey10_0_2, firstPortKey10_0_3, firstPortKey10_0_4, firstPortKey10_0_5, firstPortKey10_0_6, firstPortKey10_0_7, True.intro⟩
#print axioms firstPortKeys10Part0

theorem firstPortValue10_1_0 : firstRowOk ((10,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue10_1_0

theorem firstPortKey10_1_0 : decide (((10,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey10_1_0

theorem firstPortValue10_1_1 : firstRowOk ((10,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue10_1_1

theorem firstPortKey10_1_1 : decide (((10,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey10_1_1

theorem firstPortValue10_1_2 : firstRowOk ((10,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue10_1_2

theorem firstPortKey10_1_2 : decide (((10,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey10_1_2

theorem firstPortValue10_1_3 : firstRowOk ((10,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 10) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue10_1_3

theorem firstPortKey10_1_3 : decide (((10,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey10_1_3

theorem firstPortValues10Part1 : firstR10Part1.all firstRowOk = true := by
  simp only [firstR10Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue10_1_0, firstPortValue10_1_1, firstPortValue10_1_2, firstPortValue10_1_3]
#print axioms firstPortValues10Part1

theorem firstPortKeys10Part1 : firstR10Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey10_1_0, firstPortKey10_1_1, firstPortKey10_1_2, firstPortKey10_1_3, True.intro⟩
#print axioms firstPortKeys10Part1

theorem firstPortValues10 : firstR10.all firstRowOk = true := by
  simp only [firstR10, List.all_append, Bool.true_and, firstPortValues10Part0, firstPortValues10Part1]
#print axioms firstPortValues10

theorem firstPortKeys10 : firstR10.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10, List.all_append, Bool.true_and, firstPortKeys10Part0, firstPortKeys10Part1]
#print axioms firstPortKeys10

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue11_0_0 : firstRowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue11_0_0

theorem firstPortKey11_0_0 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey11_0_0

theorem firstPortValue11_0_1 : firstRowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue11_0_1

theorem firstPortKey11_0_1 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey11_0_1

theorem firstPortValue11_0_2 : firstRowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue11_0_2

theorem firstPortKey11_0_2 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey11_0_2

theorem firstPortValue11_0_3 : firstRowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue11_0_3

theorem firstPortKey11_0_3 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey11_0_3

theorem firstPortValue11_0_4 : firstRowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue11_0_4

theorem firstPortKey11_0_4 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey11_0_4

theorem firstPortValue11_0_5 : firstRowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue11_0_5

theorem firstPortKey11_0_5 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey11_0_5

theorem firstPortValue11_0_6 : firstRowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue11_0_6

theorem firstPortKey11_0_6 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey11_0_6

theorem firstPortValue11_0_7 : firstRowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue11_0_7

theorem firstPortKey11_0_7 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey11_0_7

theorem firstPortValues11Part0 : firstR11Part0.all firstRowOk = true := by
  simp only [firstR11Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue11_0_0, firstPortValue11_0_1, firstPortValue11_0_2, firstPortValue11_0_3, firstPortValue11_0_4, firstPortValue11_0_5, firstPortValue11_0_6, firstPortValue11_0_7]
#print axioms firstPortValues11Part0

theorem firstPortKeys11Part0 : firstR11Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey11_0_0, firstPortKey11_0_1, firstPortKey11_0_2, firstPortKey11_0_3, firstPortKey11_0_4, firstPortKey11_0_5, firstPortKey11_0_6, firstPortKey11_0_7, True.intro⟩
#print axioms firstPortKeys11Part0

theorem firstPortValue11_1_0 : firstRowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue11_1_0

theorem firstPortKey11_1_0 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey11_1_0

theorem firstPortValue11_1_1 : firstRowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue11_1_1

theorem firstPortKey11_1_1 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey11_1_1

theorem firstPortValue11_1_2 : firstRowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue11_1_2

theorem firstPortKey11_1_2 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey11_1_2

theorem firstPortValue11_1_3 : firstRowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue11_1_3

theorem firstPortKey11_1_3 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey11_1_3

theorem firstPortValue11_1_4 : firstRowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue11_1_4

theorem firstPortKey11_1_4 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey11_1_4

theorem firstPortValue11_1_5 : firstRowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue11_1_5

theorem firstPortKey11_1_5 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey11_1_5

theorem firstPortValue11_1_6 : firstRowOk ((11,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue11_1_6

theorem firstPortKey11_1_6 : decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey11_1_6

theorem firstPortValue11_1_7 : firstRowOk ((11,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 11) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue11_1_7

theorem firstPortKey11_1_7 : decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey11_1_7

theorem firstPortValues11Part1 : firstR11Part1.all firstRowOk = true := by
  simp only [firstR11Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue11_1_0, firstPortValue11_1_1, firstPortValue11_1_2, firstPortValue11_1_3, firstPortValue11_1_4, firstPortValue11_1_5, firstPortValue11_1_6, firstPortValue11_1_7]
#print axioms firstPortValues11Part1

theorem firstPortKeys11Part1 : firstR11Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey11_1_0, firstPortKey11_1_1, firstPortKey11_1_2, firstPortKey11_1_3, firstPortKey11_1_4, firstPortKey11_1_5, firstPortKey11_1_6, firstPortKey11_1_7, True.intro⟩
#print axioms firstPortKeys11Part1

theorem firstPortValues11 : firstR11.all firstRowOk = true := by
  simp only [firstR11, List.all_append, Bool.true_and, firstPortValues11Part0, firstPortValues11Part1]
#print axioms firstPortValues11

theorem firstPortKeys11 : firstR11.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11, List.all_append, Bool.true_and, firstPortKeys11Part0, firstPortKeys11Part1]
#print axioms firstPortKeys11

end Conjectures.Erdos.P931.FourThree
