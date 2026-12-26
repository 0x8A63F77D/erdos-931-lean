module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue19_0_0 : firstRowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue19_0_0

theorem firstPortKey19_0_0 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey19_0_0

theorem firstPortValue19_0_1 : firstRowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue19_0_1

theorem firstPortKey19_0_1 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey19_0_1

theorem firstPortValue19_0_2 : firstRowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue19_0_2

theorem firstPortKey19_0_2 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey19_0_2

theorem firstPortValue19_0_3 : firstRowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue19_0_3

theorem firstPortKey19_0_3 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey19_0_3

theorem firstPortValue19_0_4 : firstRowOk ((19,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue19_0_4

theorem firstPortKey19_0_4 : decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey19_0_4

theorem firstPortValue19_0_5 : firstRowOk ((19,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue19_0_5

theorem firstPortKey19_0_5 : decide (((19,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey19_0_5

theorem firstPortValue19_0_6 : firstRowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue19_0_6

theorem firstPortKey19_0_6 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey19_0_6

theorem firstPortValue19_0_7 : firstRowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue19_0_7

theorem firstPortKey19_0_7 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey19_0_7

theorem firstPortValues19Part0 : firstR19Part0.all firstRowOk = true := by
  simp only [firstR19Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue19_0_0, firstPortValue19_0_1, firstPortValue19_0_2, firstPortValue19_0_3, firstPortValue19_0_4, firstPortValue19_0_5, firstPortValue19_0_6, firstPortValue19_0_7]
#print axioms firstPortValues19Part0

theorem firstPortKeys19Part0 : firstR19Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR19Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey19_0_0, firstPortKey19_0_1, firstPortKey19_0_2, firstPortKey19_0_3, firstPortKey19_0_4, firstPortKey19_0_5, firstPortKey19_0_6, firstPortKey19_0_7, True.intro⟩
#print axioms firstPortKeys19Part0

theorem firstPortValue19_1_0 : firstRowOk ((19,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue19_1_0

theorem firstPortKey19_1_0 : decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey19_1_0

theorem firstPortValue19_1_1 : firstRowOk ((19,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue19_1_1

theorem firstPortKey19_1_1 : decide (((19,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey19_1_1

theorem firstPortValue19_1_2 : firstRowOk ((19,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue19_1_2

theorem firstPortKey19_1_2 : decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey19_1_2

theorem firstPortValue19_1_3 : firstRowOk ((19,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue19_1_3

theorem firstPortKey19_1_3 : decide (((19,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey19_1_3

theorem firstPortValue19_1_4 : firstRowOk ((19,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue19_1_4

theorem firstPortKey19_1_4 : decide (((19,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey19_1_4

theorem firstPortValue19_1_5 : firstRowOk ((19,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue19_1_5

theorem firstPortKey19_1_5 : decide (((19,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey19_1_5

theorem firstPortValue19_1_6 : firstRowOk ((19,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 19) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue19_1_6

theorem firstPortKey19_1_6 : decide (((19,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey19_1_6

theorem firstPortValues19Part1 : firstR19Part1.all firstRowOk = true := by
  simp only [firstR19Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue19_1_0, firstPortValue19_1_1, firstPortValue19_1_2, firstPortValue19_1_3, firstPortValue19_1_4, firstPortValue19_1_5, firstPortValue19_1_6]
#print axioms firstPortValues19Part1

theorem firstPortKeys19Part1 : firstR19Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR19Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey19_1_0, firstPortKey19_1_1, firstPortKey19_1_2, firstPortKey19_1_3, firstPortKey19_1_4, firstPortKey19_1_5, firstPortKey19_1_6, True.intro⟩
#print axioms firstPortKeys19Part1

theorem firstPortValues19 : firstR19.all firstRowOk = true := by
  simp only [firstR19, List.all_append, Bool.true_and, firstPortValues19Part0, firstPortValues19Part1]
#print axioms firstPortValues19

theorem firstPortKeys19 : firstR19.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR19, List.all_append, Bool.true_and, firstPortKeys19Part0, firstPortKeys19Part1]
#print axioms firstPortKeys19

end Conjectures.Erdos.P931.FourThree
