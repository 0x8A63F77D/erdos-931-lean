module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue18_0_0 : firstRowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue18_0_0

theorem firstPortKey18_0_0 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey18_0_0

theorem firstPortValue18_0_1 : firstRowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue18_0_1

theorem firstPortKey18_0_1 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey18_0_1

theorem firstPortValue18_0_2 : firstRowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue18_0_2

theorem firstPortKey18_0_2 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey18_0_2

theorem firstPortValue18_0_3 : firstRowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue18_0_3

theorem firstPortKey18_0_3 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey18_0_3

theorem firstPortValue18_0_4 : firstRowOk ((18,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue18_0_4

theorem firstPortKey18_0_4 : decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey18_0_4

theorem firstPortValue18_0_5 : firstRowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue18_0_5

theorem firstPortKey18_0_5 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey18_0_5

theorem firstPortValue18_0_6 : firstRowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue18_0_6

theorem firstPortKey18_0_6 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey18_0_6

theorem firstPortValue18_0_7 : firstRowOk ((18,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue18_0_7

theorem firstPortKey18_0_7 : decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey18_0_7

theorem firstPortValues18Part0 : firstR18Part0.all firstRowOk = true := by
  simp only [firstR18Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue18_0_0, firstPortValue18_0_1, firstPortValue18_0_2, firstPortValue18_0_3, firstPortValue18_0_4, firstPortValue18_0_5, firstPortValue18_0_6, firstPortValue18_0_7]
#print axioms firstPortValues18Part0

theorem firstPortKeys18Part0 : firstR18Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR18Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey18_0_0, firstPortKey18_0_1, firstPortKey18_0_2, firstPortKey18_0_3, firstPortKey18_0_4, firstPortKey18_0_5, firstPortKey18_0_6, firstPortKey18_0_7, True.intro⟩
#print axioms firstPortKeys18Part0

theorem firstPortValue18_1_0 : firstRowOk ((18,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue18_1_0

theorem firstPortKey18_1_0 : decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey18_1_0

theorem firstPortValue18_1_1 : firstRowOk ((18,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 18) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue18_1_1

theorem firstPortKey18_1_1 : decide (((18,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey18_1_1

theorem firstPortValues18Part1 : firstR18Part1.all firstRowOk = true := by
  simp only [firstR18Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue18_1_0, firstPortValue18_1_1]
#print axioms firstPortValues18Part1

theorem firstPortKeys18Part1 : firstR18Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR18Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey18_1_0, firstPortKey18_1_1, True.intro⟩
#print axioms firstPortKeys18Part1

theorem firstPortValues18 : firstR18.all firstRowOk = true := by
  simp only [firstR18, List.all_append, Bool.true_and, firstPortValues18Part0, firstPortValues18Part1]
#print axioms firstPortValues18

theorem firstPortKeys18 : firstR18.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR18, List.all_append, Bool.true_and, firstPortKeys18Part0, firstPortKeys18Part1]
#print axioms firstPortKeys18

end Conjectures.Erdos.P931.FourThree
