module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue13_0_0 : firstRowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue13_0_0

theorem firstPortKey13_0_0 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey13_0_0

theorem firstPortValue13_0_1 : firstRowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue13_0_1

theorem firstPortKey13_0_1 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey13_0_1

theorem firstPortValue13_0_2 : firstRowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue13_0_2

theorem firstPortKey13_0_2 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey13_0_2

theorem firstPortValue13_0_3 : firstRowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue13_0_3

theorem firstPortKey13_0_3 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey13_0_3

theorem firstPortValue13_0_4 : firstRowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue13_0_4

theorem firstPortKey13_0_4 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey13_0_4

theorem firstPortValue13_0_5 : firstRowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue13_0_5

theorem firstPortKey13_0_5 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey13_0_5

theorem firstPortValue13_0_6 : firstRowOk ((13,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry64.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup64]
  decide +kernel
#print axioms firstPortValue13_0_6

theorem firstPortKey13_0_6 : decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey13_0_6

theorem firstPortValue13_0_7 : firstRowOk ((13,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry75.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup75]
  decide +kernel
#print axioms firstPortValue13_0_7

theorem firstPortKey13_0_7 : decide (((13,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem75)
#print axioms firstPortKey13_0_7

theorem firstPortValues13Part0 : firstR13Part0.all firstRowOk = true := by
  simp only [firstR13Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_0_0, firstPortValue13_0_1, firstPortValue13_0_2, firstPortValue13_0_3, firstPortValue13_0_4, firstPortValue13_0_5, firstPortValue13_0_6, firstPortValue13_0_7]
#print axioms firstPortValues13Part0

theorem firstPortKeys13Part0 : firstR13Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_0_0, firstPortKey13_0_1, firstPortKey13_0_2, firstPortKey13_0_3, firstPortKey13_0_4, firstPortKey13_0_5, firstPortKey13_0_6, firstPortKey13_0_7, True.intro⟩
#print axioms firstPortKeys13Part0

theorem firstPortValue13_1_0 : firstRowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue13_1_0

theorem firstPortKey13_1_0 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey13_1_0

theorem firstPortValue13_1_1 : firstRowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue13_1_1

theorem firstPortKey13_1_1 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey13_1_1

theorem firstPortValue13_1_2 : firstRowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue13_1_2

theorem firstPortKey13_1_2 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey13_1_2

theorem firstPortValue13_1_3 : firstRowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue13_1_3

theorem firstPortKey13_1_3 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey13_1_3

theorem firstPortValue13_1_4 : firstRowOk ((13,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry65.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup65]
  decide +kernel
#print axioms firstPortValue13_1_4

theorem firstPortKey13_1_4 : decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey13_1_4

theorem firstPortValue13_1_5 : firstRowOk ((13,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry76.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup76]
  decide +kernel
#print axioms firstPortValue13_1_5

theorem firstPortKey13_1_5 : decide (((13,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem76)
#print axioms firstPortKey13_1_5

theorem firstPortValue13_1_6 : firstRowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue13_1_6

theorem firstPortKey13_1_6 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey13_1_6

theorem firstPortValue13_1_7 : firstRowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue13_1_7

theorem firstPortKey13_1_7 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey13_1_7

theorem firstPortValues13Part1 : firstR13Part1.all firstRowOk = true := by
  simp only [firstR13Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_1_0, firstPortValue13_1_1, firstPortValue13_1_2, firstPortValue13_1_3, firstPortValue13_1_4, firstPortValue13_1_5, firstPortValue13_1_6, firstPortValue13_1_7]
#print axioms firstPortValues13Part1

theorem firstPortKeys13Part1 : firstR13Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_1_0, firstPortKey13_1_1, firstPortKey13_1_2, firstPortKey13_1_3, firstPortKey13_1_4, firstPortKey13_1_5, firstPortKey13_1_6, firstPortKey13_1_7, True.intro⟩
#print axioms firstPortKeys13Part1

theorem firstPortValue13_2_0 : firstRowOk ((13,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry66.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup66]
  decide +kernel
#print axioms firstPortValue13_2_0

theorem firstPortKey13_2_0 : decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey13_2_0

theorem firstPortValue13_2_1 : firstRowOk ((13,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry77.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup77]
  decide +kernel
#print axioms firstPortValue13_2_1

theorem firstPortKey13_2_1 : decide (((13,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem77)
#print axioms firstPortKey13_2_1

theorem firstPortValue13_2_2 : firstRowOk ((13,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry67.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup67]
  decide +kernel
#print axioms firstPortValue13_2_2

theorem firstPortKey13_2_2 : decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey13_2_2

theorem firstPortValue13_2_3 : firstRowOk ((13,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry78.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup78]
  decide +kernel
#print axioms firstPortValue13_2_3

theorem firstPortKey13_2_3 : decide (((13,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem78)
#print axioms firstPortKey13_2_3

theorem firstPortValue13_2_4 : firstRowOk ((13,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue13_2_4

theorem firstPortKey13_2_4 : decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey13_2_4

theorem firstPortValue13_2_5 : firstRowOk ((13,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry79.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup79]
  decide +kernel
#print axioms firstPortValue13_2_5

theorem firstPortKey13_2_5 : decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey13_2_5

theorem firstPortValue13_2_6 : firstRowOk ((13,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry80.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup80]
  decide +kernel
#print axioms firstPortValue13_2_6

theorem firstPortKey13_2_6 : decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey13_2_6

theorem firstPortValue13_2_7 : firstRowOk ((13,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry93.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup93]
  decide +kernel
#print axioms firstPortValue13_2_7

theorem firstPortKey13_2_7 : decide (((13,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem93)
#print axioms firstPortKey13_2_7

theorem firstPortValues13Part2 : firstR13Part2.all firstRowOk = true := by
  simp only [firstR13Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_2_0, firstPortValue13_2_1, firstPortValue13_2_2, firstPortValue13_2_3, firstPortValue13_2_4, firstPortValue13_2_5, firstPortValue13_2_6, firstPortValue13_2_7]
#print axioms firstPortValues13Part2

theorem firstPortKeys13Part2 : firstR13Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_2_0, firstPortKey13_2_1, firstPortKey13_2_2, firstPortKey13_2_3, firstPortKey13_2_4, firstPortKey13_2_5, firstPortKey13_2_6, firstPortKey13_2_7, True.intro⟩
#print axioms firstPortKeys13Part2

theorem firstPortValue13_3_0 : firstRowOk ((13,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry81.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup81]
  decide +kernel
#print axioms firstPortValue13_3_0

theorem firstPortKey13_3_0 : decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey13_3_0

theorem firstPortValue13_3_1 : firstRowOk ((13,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry95.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup95]
  decide +kernel
#print axioms firstPortValue13_3_1

theorem firstPortKey13_3_1 : decide (((13,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem95)
#print axioms firstPortKey13_3_1

theorem firstPortValue13_3_2 : firstRowOk ((13,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue13_3_2

theorem firstPortKey13_3_2 : decide (((13,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey13_3_2

theorem firstPortValue13_3_3 : firstRowOk ((13,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue13_3_3

theorem firstPortKey13_3_3 : decide (((13,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey13_3_3

theorem firstPortValue13_3_4 : firstRowOk ((13,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue13_3_4

theorem firstPortKey13_3_4 : decide (((13,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey13_3_4

theorem firstPortValue13_3_5 : firstRowOk ((13,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry61.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup61]
  decide +kernel
#print axioms firstPortValue13_3_5

theorem firstPortKey13_3_5 : decide (((13,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey13_3_5

theorem firstPortValue13_3_6 : firstRowOk ((13,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry69.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup69]
  decide +kernel
#print axioms firstPortValue13_3_6

theorem firstPortKey13_3_6 : decide (((13,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey13_3_6

theorem firstPortValue13_3_7 : firstRowOk ((13,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue13_3_7

theorem firstPortKey13_3_7 : decide (((13,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey13_3_7

theorem firstPortValues13Part3 : firstR13Part3.all firstRowOk = true := by
  simp only [firstR13Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_3_0, firstPortValue13_3_1, firstPortValue13_3_2, firstPortValue13_3_3, firstPortValue13_3_4, firstPortValue13_3_5, firstPortValue13_3_6, firstPortValue13_3_7]
#print axioms firstPortValues13Part3

theorem firstPortKeys13Part3 : firstR13Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_3_0, firstPortKey13_3_1, firstPortKey13_3_2, firstPortKey13_3_3, firstPortKey13_3_4, firstPortKey13_3_5, firstPortKey13_3_6, firstPortKey13_3_7, True.intro⟩
#print axioms firstPortKeys13Part3

theorem firstPortValue13_4_0 : firstRowOk ((13,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry62.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup62]
  decide +kernel
#print axioms firstPortValue13_4_0

theorem firstPortKey13_4_0 : decide (((13,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey13_4_0

theorem firstPortValue13_4_1 : firstRowOk ((13,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry70.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup70]
  decide +kernel
#print axioms firstPortValue13_4_1

theorem firstPortKey13_4_1 : decide (((13,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey13_4_1

theorem firstPortValue13_4_2 : firstRowOk ((13,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry71.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup71]
  decide +kernel
#print axioms firstPortValue13_4_2

theorem firstPortKey13_4_2 : decide (((13,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey13_4_2

theorem firstPortValue13_4_3 : firstRowOk ((13,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry57.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup57]
  decide +kernel
#print axioms firstPortValue13_4_3

theorem firstPortKey13_4_3 : decide (((13,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey13_4_3

theorem firstPortValue13_4_4 : firstRowOk ((13,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry63.1)
    (firstLookupBlock firstBlockCache 13) = 0) = true
  rw [firstPortBLookup63]
  decide +kernel
#print axioms firstPortValue13_4_4

theorem firstPortKey13_4_4 : decide (((13,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey13_4_4

theorem firstPortValues13Part4 : firstR13Part4.all firstRowOk = true := by
  simp only [firstR13Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_4_0, firstPortValue13_4_1, firstPortValue13_4_2, firstPortValue13_4_3, firstPortValue13_4_4]
#print axioms firstPortValues13Part4

theorem firstPortKeys13Part4 : firstR13Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_4_0, firstPortKey13_4_1, firstPortKey13_4_2, firstPortKey13_4_3, firstPortKey13_4_4, True.intro⟩
#print axioms firstPortKeys13Part4

theorem firstPortValues13 : firstR13.all firstRowOk = true := by
  simp only [firstR13, List.all_append, Bool.true_and, firstPortValues13Part0, firstPortValues13Part1, firstPortValues13Part2, firstPortValues13Part3, firstPortValues13Part4]
#print axioms firstPortValues13

theorem firstPortKeys13 : firstR13.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13, List.all_append, Bool.true_and, firstPortKeys13Part0, firstPortKeys13Part1, firstPortKeys13Part2, firstPortKeys13Part3, firstPortKeys13Part4]
#print axioms firstPortKeys13

end Conjectures.Erdos.P931.FourThree
