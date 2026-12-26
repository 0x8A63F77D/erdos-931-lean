module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue77_0_0 : firstRowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue77_0_0

theorem firstPortKey77_0_0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey77_0_0

theorem firstPortValue77_0_1 : firstRowOk ((77,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue77_0_1

theorem firstPortKey77_0_1 : decide (((77,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey77_0_1

theorem firstPortValue77_0_2 : firstRowOk ((77,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue77_0_2

theorem firstPortKey77_0_2 : decide (((77,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey77_0_2

theorem firstPortValue77_0_3 : firstRowOk ((77,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue77_0_3

theorem firstPortKey77_0_3 : decide (((77,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey77_0_3

theorem firstPortValue77_0_4 : firstRowOk ((77,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue77_0_4

theorem firstPortKey77_0_4 : decide (((77,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey77_0_4

theorem firstPortValue77_0_5 : firstRowOk ((77,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry115.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup115]
  decide +kernel
#print axioms firstPortValue77_0_5

theorem firstPortKey77_0_5 : decide (((77,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey77_0_5

theorem firstPortValue77_0_6 : firstRowOk ((77,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue77_0_6

theorem firstPortKey77_0_6 : decide (((77,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey77_0_6

theorem firstPortValue77_0_7 : firstRowOk ((77,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue77_0_7

theorem firstPortKey77_0_7 : decide (((77,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey77_0_7

theorem firstPortValues77Part0 : firstR77Part0.all firstRowOk = true := by
  simp only [firstR77Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue77_0_0, firstPortValue77_0_1, firstPortValue77_0_2, firstPortValue77_0_3, firstPortValue77_0_4, firstPortValue77_0_5, firstPortValue77_0_6, firstPortValue77_0_7]
#print axioms firstPortValues77Part0

theorem firstPortKeys77Part0 : firstR77Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey77_0_0, firstPortKey77_0_1, firstPortKey77_0_2, firstPortKey77_0_3, firstPortKey77_0_4, firstPortKey77_0_5, firstPortKey77_0_6, firstPortKey77_0_7, True.intro⟩
#print axioms firstPortKeys77Part0

theorem firstPortValue77_1_0 : firstRowOk ((77,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue77_1_0

theorem firstPortKey77_1_0 : decide (((77,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey77_1_0

theorem firstPortValue77_1_1 : firstRowOk ((77,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry121.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup121]
  decide +kernel
#print axioms firstPortValue77_1_1

theorem firstPortKey77_1_1 : decide (((77,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey77_1_1

theorem firstPortValue77_1_2 : firstRowOk ((77,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue77_1_2

theorem firstPortKey77_1_2 : decide (((77,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey77_1_2

theorem firstPortValue77_1_3 : firstRowOk ((77,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry125.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup125]
  decide +kernel
#print axioms firstPortValue77_1_3

theorem firstPortKey77_1_3 : decide (((77,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey77_1_3

theorem firstPortValue77_1_4 : firstRowOk ((77,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry130.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup130]
  decide +kernel
#print axioms firstPortValue77_1_4

theorem firstPortKey77_1_4 : decide (((77,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey77_1_4

theorem firstPortValue77_1_5 : firstRowOk ((77,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry134.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue77_1_5

theorem firstPortKey77_1_5 : decide (((77,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey77_1_5

theorem firstPortValue77_1_6 : firstRowOk ((77,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry135.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue77_1_6

theorem firstPortKey77_1_6 : decide (((77,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey77_1_6

theorem firstPortValue77_1_7 : firstRowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 77) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue77_1_7

theorem firstPortKey77_1_7 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey77_1_7

theorem firstPortValues77Part1 : firstR77Part1.all firstRowOk = true := by
  simp only [firstR77Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue77_1_0, firstPortValue77_1_1, firstPortValue77_1_2, firstPortValue77_1_3, firstPortValue77_1_4, firstPortValue77_1_5, firstPortValue77_1_6, firstPortValue77_1_7]
#print axioms firstPortValues77Part1

theorem firstPortKeys77Part1 : firstR77Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey77_1_0, firstPortKey77_1_1, firstPortKey77_1_2, firstPortKey77_1_3, firstPortKey77_1_4, firstPortKey77_1_5, firstPortKey77_1_6, firstPortKey77_1_7, True.intro⟩
#print axioms firstPortKeys77Part1

theorem firstPortValues77 : firstR77.all firstRowOk = true := by
  simp only [firstR77, List.all_append, Bool.true_and, firstPortValues77Part0, firstPortValues77Part1]
#print axioms firstPortValues77

theorem firstPortKeys77 : firstR77.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77, List.all_append, Bool.true_and, firstPortKeys77Part0, firstPortKeys77Part1]
#print axioms firstPortKeys77

end Conjectures.Erdos.P931.FourThree
