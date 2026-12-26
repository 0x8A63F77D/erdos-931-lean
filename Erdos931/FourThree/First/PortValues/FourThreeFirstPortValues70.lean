module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue70_0_0 : firstRowOk ((70,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue70_0_0

theorem firstPortKey70_0_0 : decide (((70,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey70_0_0

theorem firstPortValue70_0_1 : firstRowOk ((70,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue70_0_1

theorem firstPortKey70_0_1 : decide (((70,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey70_0_1

theorem firstPortValue70_0_2 : firstRowOk ((70,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue70_0_2

theorem firstPortKey70_0_2 : decide (((70,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey70_0_2

theorem firstPortValue70_0_3 : firstRowOk ((70,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue70_0_3

theorem firstPortKey70_0_3 : decide (((70,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey70_0_3

theorem firstPortValue70_0_4 : firstRowOk ((70,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue70_0_4

theorem firstPortKey70_0_4 : decide (((70,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey70_0_4

theorem firstPortValue70_0_5 : firstRowOk ((70,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry115.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup115]
  decide +kernel
#print axioms firstPortValue70_0_5

theorem firstPortKey70_0_5 : decide (((70,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey70_0_5

theorem firstPortValue70_0_6 : firstRowOk ((70,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry116.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup116]
  decide +kernel
#print axioms firstPortValue70_0_6

theorem firstPortKey70_0_6 : decide (((70,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem116)
#print axioms firstPortKey70_0_6

theorem firstPortValue70_0_7 : firstRowOk ((70,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue70_0_7

theorem firstPortKey70_0_7 : decide (((70,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey70_0_7

theorem firstPortValues70Part0 : firstR70Part0.all firstRowOk = true := by
  simp only [firstR70Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_0_0, firstPortValue70_0_1, firstPortValue70_0_2, firstPortValue70_0_3, firstPortValue70_0_4, firstPortValue70_0_5, firstPortValue70_0_6, firstPortValue70_0_7]
#print axioms firstPortValues70Part0

theorem firstPortKeys70Part0 : firstR70Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_0_0, firstPortKey70_0_1, firstPortKey70_0_2, firstPortKey70_0_3, firstPortKey70_0_4, firstPortKey70_0_5, firstPortKey70_0_6, firstPortKey70_0_7, True.intro⟩
#print axioms firstPortKeys70Part0

theorem firstPortValue70_1_0 : firstRowOk ((70,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue70_1_0

theorem firstPortKey70_1_0 : decide (((70,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey70_1_0

theorem firstPortValue70_1_1 : firstRowOk ((70,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue70_1_1

theorem firstPortKey70_1_1 : decide (((70,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey70_1_1

theorem firstPortValue70_1_2 : firstRowOk ((70,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry121.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup121]
  decide +kernel
#print axioms firstPortValue70_1_2

theorem firstPortKey70_1_2 : decide (((70,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey70_1_2

theorem firstPortValue70_1_3 : firstRowOk ((70,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry122.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup122]
  decide +kernel
#print axioms firstPortValue70_1_3

theorem firstPortKey70_1_3 : decide (((70,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem122)
#print axioms firstPortKey70_1_3

theorem firstPortValue70_1_4 : firstRowOk ((70,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue70_1_4

theorem firstPortKey70_1_4 : decide (((70,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey70_1_4

theorem firstPortValue70_1_5 : firstRowOk ((70,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry125.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup125]
  decide +kernel
#print axioms firstPortValue70_1_5

theorem firstPortKey70_1_5 : decide (((70,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey70_1_5

theorem firstPortValue70_1_6 : firstRowOk ((70,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry126.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup126]
  decide +kernel
#print axioms firstPortValue70_1_6

theorem firstPortKey70_1_6 : decide (((70,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem126)
#print axioms firstPortKey70_1_6

theorem firstPortValue70_1_7 : firstRowOk ((70,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry128.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup128]
  decide +kernel
#print axioms firstPortValue70_1_7

theorem firstPortKey70_1_7 : decide (((70,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem128)
#print axioms firstPortKey70_1_7

theorem firstPortValues70Part1 : firstR70Part1.all firstRowOk = true := by
  simp only [firstR70Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_1_0, firstPortValue70_1_1, firstPortValue70_1_2, firstPortValue70_1_3, firstPortValue70_1_4, firstPortValue70_1_5, firstPortValue70_1_6, firstPortValue70_1_7]
#print axioms firstPortValues70Part1

theorem firstPortKeys70Part1 : firstR70Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_1_0, firstPortKey70_1_1, firstPortKey70_1_2, firstPortKey70_1_3, firstPortKey70_1_4, firstPortKey70_1_5, firstPortKey70_1_6, firstPortKey70_1_7, True.intro⟩
#print axioms firstPortKeys70Part1

theorem firstPortValue70_2_0 : firstRowOk ((70,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry130.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup130]
  decide +kernel
#print axioms firstPortValue70_2_0

theorem firstPortKey70_2_0 : decide (((70,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey70_2_0

theorem firstPortValue70_2_1 : firstRowOk ((70,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry131.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup131]
  decide +kernel
#print axioms firstPortValue70_2_1

theorem firstPortKey70_2_1 : decide (((70,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem131)
#print axioms firstPortKey70_2_1

theorem firstPortValue70_2_2 : firstRowOk ((70,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry134.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue70_2_2

theorem firstPortKey70_2_2 : decide (((70,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey70_2_2

theorem firstPortValue70_2_3 : firstRowOk ((70,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry135.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue70_2_3

theorem firstPortKey70_2_3 : decide (((70,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey70_2_3

theorem firstPortValue70_2_4 : firstRowOk ((70,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry136.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup136]
  decide +kernel
#print axioms firstPortValue70_2_4

theorem firstPortKey70_2_4 : decide (((70,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem136)
#print axioms firstPortKey70_2_4

theorem firstPortValue70_2_5 : firstRowOk ((70,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry137.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup137]
  decide +kernel
#print axioms firstPortValue70_2_5

theorem firstPortKey70_2_5 : decide (((70,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem137)
#print axioms firstPortKey70_2_5

theorem firstPortValue70_2_6 : firstRowOk ((70,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry140.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup140]
  decide +kernel
#print axioms firstPortValue70_2_6

theorem firstPortKey70_2_6 : decide (((70,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem140)
#print axioms firstPortKey70_2_6

theorem firstPortValue70_2_7 : firstRowOk ((70,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry141.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup141]
  decide +kernel
#print axioms firstPortValue70_2_7

theorem firstPortKey70_2_7 : decide (((70,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem141)
#print axioms firstPortKey70_2_7

theorem firstPortValues70Part2 : firstR70Part2.all firstRowOk = true := by
  simp only [firstR70Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_2_0, firstPortValue70_2_1, firstPortValue70_2_2, firstPortValue70_2_3, firstPortValue70_2_4, firstPortValue70_2_5, firstPortValue70_2_6, firstPortValue70_2_7]
#print axioms firstPortValues70Part2

theorem firstPortKeys70Part2 : firstR70Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_2_0, firstPortKey70_2_1, firstPortKey70_2_2, firstPortKey70_2_3, firstPortKey70_2_4, firstPortKey70_2_5, firstPortKey70_2_6, firstPortKey70_2_7, True.intro⟩
#print axioms firstPortKeys70Part2

theorem firstPortValue70_3_0 : firstRowOk ((70,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry146.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup146]
  decide +kernel
#print axioms firstPortValue70_3_0

theorem firstPortKey70_3_0 : decide (((70,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem146)
#print axioms firstPortKey70_3_0

theorem firstPortValue70_3_1 : firstRowOk ((70,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue70_3_1

theorem firstPortKey70_3_1 : decide (((70,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey70_3_1

theorem firstPortValue70_3_2 : firstRowOk ((70,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 70) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue70_3_2

theorem firstPortKey70_3_2 : decide (((70,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey70_3_2

theorem firstPortValues70Part3 : firstR70Part3.all firstRowOk = true := by
  simp only [firstR70Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_3_0, firstPortValue70_3_1, firstPortValue70_3_2]
#print axioms firstPortValues70Part3

theorem firstPortKeys70Part3 : firstR70Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_3_0, firstPortKey70_3_1, firstPortKey70_3_2, True.intro⟩
#print axioms firstPortKeys70Part3

theorem firstPortValues70 : firstR70.all firstRowOk = true := by
  simp only [firstR70, List.all_append, Bool.true_and, firstPortValues70Part0, firstPortValues70Part1, firstPortValues70Part2, firstPortValues70Part3]
#print axioms firstPortValues70

theorem firstPortKeys70 : firstR70.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70, List.all_append, Bool.true_and, firstPortKeys70Part0, firstPortKeys70Part1, firstPortKeys70Part2, firstPortKeys70Part3]
#print axioms firstPortKeys70

end Conjectures.Erdos.P931.FourThree
