module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue63_0_0 : firstRowOk ((63,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue63_0_0

theorem firstPortKey63_0_0 : decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey63_0_0

theorem firstPortValue63_0_1 : firstRowOk ((63,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue63_0_1

theorem firstPortKey63_0_1 : decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey63_0_1

theorem firstPortValue63_0_2 : firstRowOk ((63,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue63_0_2

theorem firstPortKey63_0_2 : decide (((63,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey63_0_2

theorem firstPortValue63_0_3 : firstRowOk ((63,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue63_0_3

theorem firstPortKey63_0_3 : decide (((63,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey63_0_3

theorem firstPortValue63_0_4 : firstRowOk ((63,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue63_0_4

theorem firstPortKey63_0_4 : decide (((63,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey63_0_4

theorem firstPortValue63_0_5 : firstRowOk ((63,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry115.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup115]
  decide +kernel
#print axioms firstPortValue63_0_5

theorem firstPortKey63_0_5 : decide (((63,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey63_0_5

theorem firstPortValue63_0_6 : firstRowOk ((63,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry116.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup116]
  decide +kernel
#print axioms firstPortValue63_0_6

theorem firstPortKey63_0_6 : decide (((63,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem116)
#print axioms firstPortKey63_0_6

theorem firstPortValue63_0_7 : firstRowOk ((63,⟨3,0,1,1,7,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry117.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup117]
  decide +kernel
#print axioms firstPortValue63_0_7

theorem firstPortKey63_0_7 : decide (((63,⟨3,0,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem117)
#print axioms firstPortKey63_0_7

theorem firstPortValues63Part0 : firstR63Part0.all firstRowOk = true := by
  simp only [firstR63Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_0_0, firstPortValue63_0_1, firstPortValue63_0_2, firstPortValue63_0_3, firstPortValue63_0_4, firstPortValue63_0_5, firstPortValue63_0_6, firstPortValue63_0_7]
#print axioms firstPortValues63Part0

theorem firstPortKeys63Part0 : firstR63Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_0_0, firstPortKey63_0_1, firstPortKey63_0_2, firstPortKey63_0_3, firstPortKey63_0_4, firstPortKey63_0_5, firstPortKey63_0_6, firstPortKey63_0_7, True.intro⟩
#print axioms firstPortKeys63Part0

theorem firstPortValue63_1_0 : firstRowOk ((63,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue63_1_0

theorem firstPortKey63_1_0 : decide (((63,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey63_1_0

theorem firstPortValue63_1_1 : firstRowOk ((63,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue63_1_1

theorem firstPortKey63_1_1 : decide (((63,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey63_1_1

theorem firstPortValue63_1_2 : firstRowOk ((63,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue63_1_2

theorem firstPortKey63_1_2 : decide (((63,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey63_1_2

theorem firstPortValue63_1_3 : firstRowOk ((63,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry121.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup121]
  decide +kernel
#print axioms firstPortValue63_1_3

theorem firstPortKey63_1_3 : decide (((63,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey63_1_3

theorem firstPortValue63_1_4 : firstRowOk ((63,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry122.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup122]
  decide +kernel
#print axioms firstPortValue63_1_4

theorem firstPortKey63_1_4 : decide (((63,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem122)
#print axioms firstPortKey63_1_4

theorem firstPortValue63_1_5 : firstRowOk ((63,⟨3,0,1,1,5,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry123.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup123]
  decide +kernel
#print axioms firstPortValue63_1_5

theorem firstPortKey63_1_5 : decide (((63,⟨3,0,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem123)
#print axioms firstPortKey63_1_5

theorem firstPortValue63_1_6 : firstRowOk ((63,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue63_1_6

theorem firstPortKey63_1_6 : decide (((63,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey63_1_6

theorem firstPortValue63_1_7 : firstRowOk ((63,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry125.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup125]
  decide +kernel
#print axioms firstPortValue63_1_7

theorem firstPortKey63_1_7 : decide (((63,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey63_1_7

theorem firstPortValues63Part1 : firstR63Part1.all firstRowOk = true := by
  simp only [firstR63Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_1_0, firstPortValue63_1_1, firstPortValue63_1_2, firstPortValue63_1_3, firstPortValue63_1_4, firstPortValue63_1_5, firstPortValue63_1_6, firstPortValue63_1_7]
#print axioms firstPortValues63Part1

theorem firstPortKeys63Part1 : firstR63Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_1_0, firstPortKey63_1_1, firstPortKey63_1_2, firstPortKey63_1_3, firstPortKey63_1_4, firstPortKey63_1_5, firstPortKey63_1_6, firstPortKey63_1_7, True.intro⟩
#print axioms firstPortKeys63Part1

theorem firstPortValue63_2_0 : firstRowOk ((63,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry126.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup126]
  decide +kernel
#print axioms firstPortValue63_2_0

theorem firstPortKey63_2_0 : decide (((63,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem126)
#print axioms firstPortKey63_2_0

theorem firstPortValue63_2_1 : firstRowOk ((63,⟨3,0,1,1,3,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry127.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup127]
  decide +kernel
#print axioms firstPortValue63_2_1

theorem firstPortKey63_2_1 : decide (((63,⟨3,0,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem127)
#print axioms firstPortKey63_2_1

theorem firstPortValue63_2_2 : firstRowOk ((63,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry128.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup128]
  decide +kernel
#print axioms firstPortValue63_2_2

theorem firstPortKey63_2_2 : decide (((63,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem128)
#print axioms firstPortKey63_2_2

theorem firstPortValue63_2_3 : firstRowOk ((63,⟨3,0,1,1,1,3⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry129.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup129]
  decide +kernel
#print axioms firstPortValue63_2_3

theorem firstPortKey63_2_3 : decide (((63,⟨3,0,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem129)
#print axioms firstPortKey63_2_3

theorem firstPortValue63_2_4 : firstRowOk ((63,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry130.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup130]
  decide +kernel
#print axioms firstPortValue63_2_4

theorem firstPortKey63_2_4 : decide (((63,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey63_2_4

theorem firstPortValue63_2_5 : firstRowOk ((63,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry131.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup131]
  decide +kernel
#print axioms firstPortValue63_2_5

theorem firstPortKey63_2_5 : decide (((63,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem131)
#print axioms firstPortKey63_2_5

theorem firstPortValue63_2_6 : firstRowOk ((63,⟨3,0,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry132.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup132]
  decide +kernel
#print axioms firstPortValue63_2_6

theorem firstPortKey63_2_6 : decide (((63,⟨3,0,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem132)
#print axioms firstPortKey63_2_6

theorem firstPortValue63_2_7 : firstRowOk ((63,⟨3,0,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry133.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup133]
  decide +kernel
#print axioms firstPortValue63_2_7

theorem firstPortKey63_2_7 : decide (((63,⟨3,0,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem133)
#print axioms firstPortKey63_2_7

theorem firstPortValues63Part2 : firstR63Part2.all firstRowOk = true := by
  simp only [firstR63Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_2_0, firstPortValue63_2_1, firstPortValue63_2_2, firstPortValue63_2_3, firstPortValue63_2_4, firstPortValue63_2_5, firstPortValue63_2_6, firstPortValue63_2_7]
#print axioms firstPortValues63Part2

theorem firstPortKeys63Part2 : firstR63Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_2_0, firstPortKey63_2_1, firstPortKey63_2_2, firstPortKey63_2_3, firstPortKey63_2_4, firstPortKey63_2_5, firstPortKey63_2_6, firstPortKey63_2_7, True.intro⟩
#print axioms firstPortKeys63Part2

theorem firstPortValue63_3_0 : firstRowOk ((63,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry134.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue63_3_0

theorem firstPortKey63_3_0 : decide (((63,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey63_3_0

theorem firstPortValue63_3_1 : firstRowOk ((63,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry135.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue63_3_1

theorem firstPortKey63_3_1 : decide (((63,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey63_3_1

theorem firstPortValue63_3_2 : firstRowOk ((63,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry136.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup136]
  decide +kernel
#print axioms firstPortValue63_3_2

theorem firstPortKey63_3_2 : decide (((63,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem136)
#print axioms firstPortKey63_3_2

theorem firstPortValue63_3_3 : firstRowOk ((63,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry137.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup137]
  decide +kernel
#print axioms firstPortValue63_3_3

theorem firstPortKey63_3_3 : decide (((63,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem137)
#print axioms firstPortKey63_3_3

theorem firstPortValue63_3_4 : firstRowOk ((63,⟨3,0,2,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry138.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup138]
  decide +kernel
#print axioms firstPortValue63_3_4

theorem firstPortKey63_3_4 : decide (((63,⟨3,0,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem138)
#print axioms firstPortKey63_3_4

theorem firstPortValue63_3_5 : firstRowOk ((63,⟨3,0,2,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry139.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup139]
  decide +kernel
#print axioms firstPortValue63_3_5

theorem firstPortKey63_3_5 : decide (((63,⟨3,0,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem139)
#print axioms firstPortKey63_3_5

theorem firstPortValue63_3_6 : firstRowOk ((63,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry140.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup140]
  decide +kernel
#print axioms firstPortValue63_3_6

theorem firstPortKey63_3_6 : decide (((63,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem140)
#print axioms firstPortKey63_3_6

theorem firstPortValue63_3_7 : firstRowOk ((63,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry141.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup141]
  decide +kernel
#print axioms firstPortValue63_3_7

theorem firstPortKey63_3_7 : decide (((63,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem141)
#print axioms firstPortKey63_3_7

theorem firstPortValues63Part3 : firstR63Part3.all firstRowOk = true := by
  simp only [firstR63Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_3_0, firstPortValue63_3_1, firstPortValue63_3_2, firstPortValue63_3_3, firstPortValue63_3_4, firstPortValue63_3_5, firstPortValue63_3_6, firstPortValue63_3_7]
#print axioms firstPortValues63Part3

theorem firstPortKeys63Part3 : firstR63Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_3_0, firstPortKey63_3_1, firstPortKey63_3_2, firstPortKey63_3_3, firstPortKey63_3_4, firstPortKey63_3_5, firstPortKey63_3_6, firstPortKey63_3_7, True.intro⟩
#print axioms firstPortKeys63Part3

theorem firstPortValue63_4_0 : firstRowOk ((63,⟨3,0,2,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry142.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup142]
  decide +kernel
#print axioms firstPortValue63_4_0

theorem firstPortKey63_4_0 : decide (((63,⟨3,0,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem142)
#print axioms firstPortKey63_4_0

theorem firstPortValue63_4_1 : firstRowOk ((63,⟨3,0,2,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry143.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup143]
  decide +kernel
#print axioms firstPortValue63_4_1

theorem firstPortKey63_4_1 : decide (((63,⟨3,0,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem143)
#print axioms firstPortKey63_4_1

theorem firstPortValue63_4_2 : firstRowOk ((63,⟨3,0,2,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry144.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup144]
  decide +kernel
#print axioms firstPortValue63_4_2

theorem firstPortKey63_4_2 : decide (((63,⟨3,0,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem144)
#print axioms firstPortKey63_4_2

theorem firstPortValue63_4_3 : firstRowOk ((63,⟨3,0,2,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry145.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup145]
  decide +kernel
#print axioms firstPortValue63_4_3

theorem firstPortKey63_4_3 : decide (((63,⟨3,0,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem145)
#print axioms firstPortKey63_4_3

theorem firstPortValue63_4_4 : firstRowOk ((63,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry146.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup146]
  decide +kernel
#print axioms firstPortValue63_4_4

theorem firstPortKey63_4_4 : decide (((63,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem146)
#print axioms firstPortKey63_4_4

theorem firstPortValue63_4_5 : firstRowOk ((63,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry147.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup147]
  decide +kernel
#print axioms firstPortValue63_4_5

theorem firstPortKey63_4_5 : decide (((63,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem147)
#print axioms firstPortKey63_4_5

theorem firstPortValue63_4_6 : firstRowOk ((63,⟨3,0,3,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry148.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup148]
  decide +kernel
#print axioms firstPortValue63_4_6

theorem firstPortKey63_4_6 : decide (((63,⟨3,0,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem148)
#print axioms firstPortKey63_4_6

theorem firstPortValue63_4_7 : firstRowOk ((63,⟨3,0,3,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry149.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup149]
  decide +kernel
#print axioms firstPortValue63_4_7

theorem firstPortKey63_4_7 : decide (((63,⟨3,0,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem149)
#print axioms firstPortKey63_4_7

theorem firstPortValues63Part4 : firstR63Part4.all firstRowOk = true := by
  simp only [firstR63Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_4_0, firstPortValue63_4_1, firstPortValue63_4_2, firstPortValue63_4_3, firstPortValue63_4_4, firstPortValue63_4_5, firstPortValue63_4_6, firstPortValue63_4_7]
#print axioms firstPortValues63Part4

theorem firstPortKeys63Part4 : firstR63Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_4_0, firstPortKey63_4_1, firstPortKey63_4_2, firstPortKey63_4_3, firstPortKey63_4_4, firstPortKey63_4_5, firstPortKey63_4_6, firstPortKey63_4_7, True.intro⟩
#print axioms firstPortKeys63Part4

theorem firstPortValue63_5_0 : firstRowOk ((63,⟨3,0,3,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry150.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup150]
  decide +kernel
#print axioms firstPortValue63_5_0

theorem firstPortKey63_5_0 : decide (((63,⟨3,0,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem150)
#print axioms firstPortKey63_5_0

theorem firstPortValue63_5_1 : firstRowOk ((63,⟨3,0,3,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry151.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup151]
  decide +kernel
#print axioms firstPortValue63_5_1

theorem firstPortKey63_5_1 : decide (((63,⟨3,0,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem151)
#print axioms firstPortKey63_5_1

theorem firstPortValue63_5_2 : firstRowOk ((63,⟨3,0,4,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry152.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup152]
  decide +kernel
#print axioms firstPortValue63_5_2

theorem firstPortKey63_5_2 : decide (((63,⟨3,0,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem152)
#print axioms firstPortKey63_5_2

theorem firstPortValue63_5_3 : firstRowOk ((63,⟨3,0,4,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry153.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup153]
  decide +kernel
#print axioms firstPortValue63_5_3

theorem firstPortKey63_5_3 : decide (((63,⟨3,0,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem153)
#print axioms firstPortKey63_5_3

theorem firstPortValue63_5_4 : firstRowOk ((63,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue63_5_4

theorem firstPortKey63_5_4 : decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey63_5_4

theorem firstPortValue63_5_5 : firstRowOk ((63,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue63_5_5

theorem firstPortKey63_5_5 : decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey63_5_5

theorem firstPortValue63_5_6 : firstRowOk ((63,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue63_5_6

theorem firstPortKey63_5_6 : decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey63_5_6

theorem firstPortValue63_5_7 : firstRowOk ((63,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue63_5_7

theorem firstPortKey63_5_7 : decide (((63,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey63_5_7

theorem firstPortValues63Part5 : firstR63Part5.all firstRowOk = true := by
  simp only [firstR63Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_5_0, firstPortValue63_5_1, firstPortValue63_5_2, firstPortValue63_5_3, firstPortValue63_5_4, firstPortValue63_5_5, firstPortValue63_5_6, firstPortValue63_5_7]
#print axioms firstPortValues63Part5

theorem firstPortKeys63Part5 : firstR63Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_5_0, firstPortKey63_5_1, firstPortKey63_5_2, firstPortKey63_5_3, firstPortKey63_5_4, firstPortKey63_5_5, firstPortKey63_5_6, firstPortKey63_5_7, True.intro⟩
#print axioms firstPortKeys63Part5

theorem firstPortValue63_6_0 : firstRowOk ((63,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry158.1)
    (firstLookupBlock firstBlockCache 63) = 0) = true
  rw [firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue63_6_0

theorem firstPortKey63_6_0 : decide (((63,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey63_6_0

theorem firstPortValues63Part6 : firstR63Part6.all firstRowOk = true := by
  simp only [firstR63Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_6_0]
#print axioms firstPortValues63Part6

theorem firstPortKeys63Part6 : firstR63Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_6_0, True.intro⟩
#print axioms firstPortKeys63Part6

theorem firstPortValues63 : firstR63.all firstRowOk = true := by
  simp only [firstR63, List.all_append, Bool.true_and, firstPortValues63Part0, firstPortValues63Part1, firstPortValues63Part2, firstPortValues63Part3, firstPortValues63Part4, firstPortValues63Part5, firstPortValues63Part6]
#print axioms firstPortValues63

theorem firstPortKeys63 : firstR63.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63, List.all_append, Bool.true_and, firstPortKeys63Part0, firstPortKeys63Part1, firstPortKeys63Part2, firstPortKeys63Part3, firstPortKeys63Part4, firstPortKeys63Part5, firstPortKeys63Part6]
#print axioms firstPortKeys63

end Conjectures.Erdos.P931.FourThree
