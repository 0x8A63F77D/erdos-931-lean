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

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue20_0_0 : firstRowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue20_0_0

theorem firstPortKey20_0_0 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey20_0_0

theorem firstPortValue20_0_1 : firstRowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue20_0_1

theorem firstPortKey20_0_1 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey20_0_1

theorem firstPortValue20_0_2 : firstRowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue20_0_2

theorem firstPortKey20_0_2 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey20_0_2

theorem firstPortValue20_0_3 : firstRowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue20_0_3

theorem firstPortKey20_0_3 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey20_0_3

theorem firstPortValue20_0_4 : firstRowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue20_0_4

theorem firstPortKey20_0_4 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey20_0_4

theorem firstPortValue20_0_5 : firstRowOk ((20,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue20_0_5

theorem firstPortKey20_0_5 : decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey20_0_5

theorem firstPortValue20_0_6 : firstRowOk ((20,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry64.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup64]
  decide +kernel
#print axioms firstPortValue20_0_6

theorem firstPortKey20_0_6 : decide (((20,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey20_0_6

theorem firstPortValue20_0_7 : firstRowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue20_0_7

theorem firstPortKey20_0_7 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey20_0_7

theorem firstPortValues20Part0 : firstR20Part0.all firstRowOk = true := by
  simp only [firstR20Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue20_0_0, firstPortValue20_0_1, firstPortValue20_0_2, firstPortValue20_0_3, firstPortValue20_0_4, firstPortValue20_0_5, firstPortValue20_0_6, firstPortValue20_0_7]
#print axioms firstPortValues20Part0

theorem firstPortKeys20Part0 : firstR20Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey20_0_0, firstPortKey20_0_1, firstPortKey20_0_2, firstPortKey20_0_3, firstPortKey20_0_4, firstPortKey20_0_5, firstPortKey20_0_6, firstPortKey20_0_7, True.intro⟩
#print axioms firstPortKeys20Part0

theorem firstPortValue20_1_0 : firstRowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue20_1_0

theorem firstPortKey20_1_0 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey20_1_0

theorem firstPortValue20_1_1 : firstRowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue20_1_1

theorem firstPortKey20_1_1 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey20_1_1

theorem firstPortValue20_1_2 : firstRowOk ((20,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue20_1_2

theorem firstPortKey20_1_2 : decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey20_1_2

theorem firstPortValue20_1_3 : firstRowOk ((20,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry65.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup65]
  decide +kernel
#print axioms firstPortValue20_1_3

theorem firstPortKey20_1_3 : decide (((20,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey20_1_3

theorem firstPortValue20_1_4 : firstRowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue20_1_4

theorem firstPortKey20_1_4 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey20_1_4

theorem firstPortValue20_1_5 : firstRowOk ((20,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue20_1_5

theorem firstPortKey20_1_5 : decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey20_1_5

theorem firstPortValue20_1_6 : firstRowOk ((20,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry66.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup66]
  decide +kernel
#print axioms firstPortValue20_1_6

theorem firstPortKey20_1_6 : decide (((20,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey20_1_6

theorem firstPortValue20_1_7 : firstRowOk ((20,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry67.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup67]
  decide +kernel
#print axioms firstPortValue20_1_7

theorem firstPortKey20_1_7 : decide (((20,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey20_1_7

theorem firstPortValues20Part1 : firstR20Part1.all firstRowOk = true := by
  simp only [firstR20Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue20_1_0, firstPortValue20_1_1, firstPortValue20_1_2, firstPortValue20_1_3, firstPortValue20_1_4, firstPortValue20_1_5, firstPortValue20_1_6, firstPortValue20_1_7]
#print axioms firstPortValues20Part1

theorem firstPortKeys20Part1 : firstR20Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey20_1_0, firstPortKey20_1_1, firstPortKey20_1_2, firstPortKey20_1_3, firstPortKey20_1_4, firstPortKey20_1_5, firstPortKey20_1_6, firstPortKey20_1_7, True.intro⟩
#print axioms firstPortKeys20Part1

theorem firstPortValue20_2_0 : firstRowOk ((20,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue20_2_0

theorem firstPortKey20_2_0 : decide (((20,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey20_2_0

theorem firstPortValue20_2_1 : firstRowOk ((20,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry79.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup79]
  decide +kernel
#print axioms firstPortValue20_2_1

theorem firstPortKey20_2_1 : decide (((20,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey20_2_1

theorem firstPortValue20_2_2 : firstRowOk ((20,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry80.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup80]
  decide +kernel
#print axioms firstPortValue20_2_2

theorem firstPortKey20_2_2 : decide (((20,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey20_2_2

theorem firstPortValue20_2_3 : firstRowOk ((20,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry81.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup81]
  decide +kernel
#print axioms firstPortValue20_2_3

theorem firstPortKey20_2_3 : decide (((20,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey20_2_3

theorem firstPortValue20_2_4 : firstRowOk ((20,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
#print axioms firstPortValue20_2_4

theorem firstPortKey20_2_4 : decide (((20,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey20_2_4

theorem firstPortValue20_2_5 : firstRowOk ((20,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry51.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup51]
  decide +kernel
#print axioms firstPortValue20_2_5

theorem firstPortKey20_2_5 : decide (((20,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey20_2_5

theorem firstPortValue20_2_6 : firstRowOk ((20,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry55.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup55]
  decide +kernel
#print axioms firstPortValue20_2_6

theorem firstPortKey20_2_6 : decide (((20,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey20_2_6

theorem firstPortValue20_2_7 : firstRowOk ((20,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry56.1)
    (firstLookupBlock firstBlockCache 20) = 0) = true
  rw [firstPortBLookup56]
  decide +kernel
#print axioms firstPortValue20_2_7

theorem firstPortKey20_2_7 : decide (((20,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey20_2_7

theorem firstPortValues20Part2 : firstR20Part2.all firstRowOk = true := by
  simp only [firstR20Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue20_2_0, firstPortValue20_2_1, firstPortValue20_2_2, firstPortValue20_2_3, firstPortValue20_2_4, firstPortValue20_2_5, firstPortValue20_2_6, firstPortValue20_2_7]
#print axioms firstPortValues20Part2

theorem firstPortKeys20Part2 : firstR20Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey20_2_0, firstPortKey20_2_1, firstPortKey20_2_2, firstPortKey20_2_3, firstPortKey20_2_4, firstPortKey20_2_5, firstPortKey20_2_6, firstPortKey20_2_7, True.intro⟩
#print axioms firstPortKeys20Part2

theorem firstPortValues20 : firstR20.all firstRowOk = true := by
  simp only [firstR20, List.all_append, Bool.true_and, firstPortValues20Part0, firstPortValues20Part1, firstPortValues20Part2]
#print axioms firstPortValues20

theorem firstPortKeys20 : firstR20.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20, List.all_append, Bool.true_and, firstPortKeys20Part0, firstPortKeys20Part1, firstPortKeys20Part2]
#print axioms firstPortKeys20

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue21_0_0 : firstRowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue21_0_0

theorem firstPortKey21_0_0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey21_0_0

theorem firstPortValue21_0_1 : firstRowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue21_0_1

theorem firstPortKey21_0_1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey21_0_1

theorem firstPortValue21_0_2 : firstRowOk ((21,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue21_0_2

theorem firstPortKey21_0_2 : decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey21_0_2

theorem firstPortValue21_0_3 : firstRowOk ((21,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue21_0_3

theorem firstPortKey21_0_3 : decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey21_0_3

theorem firstPortValue21_0_4 : firstRowOk ((21,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry4.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup4]
  decide +kernel
#print axioms firstPortValue21_0_4

theorem firstPortKey21_0_4 : decide (((21,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey21_0_4

theorem firstPortValue21_0_5 : firstRowOk ((21,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue21_0_5

theorem firstPortKey21_0_5 : decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey21_0_5

theorem firstPortValue21_0_6 : firstRowOk ((21,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue21_0_6

theorem firstPortKey21_0_6 : decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey21_0_6

theorem firstPortValue21_0_7 : firstRowOk ((21,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry10.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup10]
  decide +kernel
#print axioms firstPortValue21_0_7

theorem firstPortKey21_0_7 : decide (((21,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey21_0_7

theorem firstPortValues21Part0 : firstR21Part0.all firstRowOk = true := by
  simp only [firstR21Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue21_0_0, firstPortValue21_0_1, firstPortValue21_0_2, firstPortValue21_0_3, firstPortValue21_0_4, firstPortValue21_0_5, firstPortValue21_0_6, firstPortValue21_0_7]
#print axioms firstPortValues21Part0

theorem firstPortKeys21Part0 : firstR21Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey21_0_0, firstPortKey21_0_1, firstPortKey21_0_2, firstPortKey21_0_3, firstPortKey21_0_4, firstPortKey21_0_5, firstPortKey21_0_6, firstPortKey21_0_7, True.intro⟩
#print axioms firstPortKeys21Part0

theorem firstPortValue21_1_0 : firstRowOk ((21,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry14.1)
    (firstLookupBlock firstBlockCache 21) = 0) = true
  rw [firstPortBLookup14]
  decide +kernel
#print axioms firstPortValue21_1_0

theorem firstPortKey21_1_0 : decide (((21,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey21_1_0

theorem firstPortValues21Part1 : firstR21Part1.all firstRowOk = true := by
  simp only [firstR21Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue21_1_0]
#print axioms firstPortValues21Part1

theorem firstPortKeys21Part1 : firstR21Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey21_1_0, True.intro⟩
#print axioms firstPortKeys21Part1

theorem firstPortValues21 : firstR21.all firstRowOk = true := by
  simp only [firstR21, List.all_append, Bool.true_and, firstPortValues21Part0, firstPortValues21Part1]
#print axioms firstPortValues21

theorem firstPortKeys21 : firstR21.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21, List.all_append, Bool.true_and, firstPortKeys21Part0, firstPortKeys21Part1]
#print axioms firstPortKeys21

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue22_0_0 : firstRowOk ((22,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue22_0_0

theorem firstPortKey22_0_0 : decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey22_0_0

theorem firstPortValue22_0_1 : firstRowOk ((22,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue22_0_1

theorem firstPortKey22_0_1 : decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey22_0_1

theorem firstPortValue22_0_2 : firstRowOk ((22,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue22_0_2

theorem firstPortKey22_0_2 : decide (((22,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey22_0_2

theorem firstPortValue22_0_3 : firstRowOk ((22,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue22_0_3

theorem firstPortKey22_0_3 : decide (((22,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey22_0_3

theorem firstPortValue22_0_4 : firstRowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 22) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue22_0_4

theorem firstPortKey22_0_4 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey22_0_4

theorem firstPortValues22Part0 : firstR22Part0.all firstRowOk = true := by
  simp only [firstR22Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue22_0_0, firstPortValue22_0_1, firstPortValue22_0_2, firstPortValue22_0_3, firstPortValue22_0_4]
#print axioms firstPortValues22Part0

theorem firstPortKeys22Part0 : firstR22Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR22Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey22_0_0, firstPortKey22_0_1, firstPortKey22_0_2, firstPortKey22_0_3, firstPortKey22_0_4, True.intro⟩
#print axioms firstPortKeys22Part0

theorem firstPortValues22 : firstR22.all firstRowOk = true := firstPortValues22Part0
#print axioms firstPortValues22

theorem firstPortKeys22 : firstR22.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys22Part0
#print axioms firstPortKeys22

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue23_0_0 : firstRowOk ((23,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 23) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue23_0_0

theorem firstPortKey23_0_0 : decide (((23,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey23_0_0

theorem firstPortValue23_0_1 : firstRowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 23) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue23_0_1

theorem firstPortKey23_0_1 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey23_0_1

theorem firstPortValue23_0_2 : firstRowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 23) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue23_0_2

theorem firstPortKey23_0_2 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey23_0_2

theorem firstPortValues23Part0 : firstR23Part0.all firstRowOk = true := by
  simp only [firstR23Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue23_0_0, firstPortValue23_0_1, firstPortValue23_0_2]
#print axioms firstPortValues23Part0

theorem firstPortKeys23Part0 : firstR23Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR23Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey23_0_0, firstPortKey23_0_1, firstPortKey23_0_2, True.intro⟩
#print axioms firstPortKeys23Part0

theorem firstPortValues23 : firstR23.all firstRowOk = true := firstPortValues23Part0
#print axioms firstPortValues23

theorem firstPortKeys23 : firstR23.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys23Part0
#print axioms firstPortKeys23

end Conjectures.Erdos.P931.FourThree
