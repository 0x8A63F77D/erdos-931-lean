module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue71_0_0 : firstRowOk ((71,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue71_0_0

theorem firstPortKey71_0_0 : decide (((71,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey71_0_0

theorem firstPortValue71_0_1 : firstRowOk ((71,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue71_0_1

theorem firstPortKey71_0_1 : decide (((71,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey71_0_1

theorem firstPortValue71_0_2 : firstRowOk ((71,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue71_0_2

theorem firstPortKey71_0_2 : decide (((71,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey71_0_2

theorem firstPortValue71_0_3 : firstRowOk ((71,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue71_0_3

theorem firstPortKey71_0_3 : decide (((71,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey71_0_3

theorem firstPortValue71_0_4 : firstRowOk ((71,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue71_0_4

theorem firstPortKey71_0_4 : decide (((71,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey71_0_4

theorem firstPortValue71_0_5 : firstRowOk ((71,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue71_0_5

theorem firstPortKey71_0_5 : decide (((71,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey71_0_5

theorem firstPortValue71_0_6 : firstRowOk ((71,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue71_0_6

theorem firstPortKey71_0_6 : decide (((71,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey71_0_6

theorem firstPortValue71_0_7 : firstRowOk ((71,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue71_0_7

theorem firstPortKey71_0_7 : decide (((71,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey71_0_7

theorem firstPortValues71Part0 : firstR71Part0.all firstRowOk = true := by
  simp only [firstR71Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue71_0_0, firstPortValue71_0_1, firstPortValue71_0_2, firstPortValue71_0_3, firstPortValue71_0_4, firstPortValue71_0_5, firstPortValue71_0_6, firstPortValue71_0_7]
#print axioms firstPortValues71Part0

theorem firstPortKeys71Part0 : firstR71Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey71_0_0, firstPortKey71_0_1, firstPortKey71_0_2, firstPortKey71_0_3, firstPortKey71_0_4, firstPortKey71_0_5, firstPortKey71_0_6, firstPortKey71_0_7, True.intro⟩
#print axioms firstPortKeys71Part0

theorem firstPortValue71_1_0 : firstRowOk ((71,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue71_1_0

theorem firstPortKey71_1_0 : decide (((71,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey71_1_0

theorem firstPortValue71_1_1 : firstRowOk ((71,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry134.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup134]
  decide +kernel
#print axioms firstPortValue71_1_1

theorem firstPortKey71_1_1 : decide (((71,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey71_1_1

theorem firstPortValue71_1_2 : firstRowOk ((71,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry135.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup135]
  decide +kernel
#print axioms firstPortValue71_1_2

theorem firstPortKey71_1_2 : decide (((71,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey71_1_2

theorem firstPortValue71_1_3 : firstRowOk ((71,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue71_1_3

theorem firstPortKey71_1_3 : decide (((71,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey71_1_3

theorem firstPortValue71_1_4 : firstRowOk ((71,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue71_1_4

theorem firstPortKey71_1_4 : decide (((71,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey71_1_4

theorem firstPortValue71_1_5 : firstRowOk ((71,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue71_1_5

theorem firstPortKey71_1_5 : decide (((71,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey71_1_5

theorem firstPortValue71_1_6 : firstRowOk ((71,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 71) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue71_1_6

theorem firstPortKey71_1_6 : decide (((71,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey71_1_6

theorem firstPortValues71Part1 : firstR71Part1.all firstRowOk = true := by
  simp only [firstR71Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue71_1_0, firstPortValue71_1_1, firstPortValue71_1_2, firstPortValue71_1_3, firstPortValue71_1_4, firstPortValue71_1_5, firstPortValue71_1_6]
#print axioms firstPortValues71Part1

theorem firstPortKeys71Part1 : firstR71Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey71_1_0, firstPortKey71_1_1, firstPortKey71_1_2, firstPortKey71_1_3, firstPortKey71_1_4, firstPortKey71_1_5, firstPortKey71_1_6, True.intro⟩
#print axioms firstPortKeys71Part1

theorem firstPortValues71 : firstR71.all firstRowOk = true := by
  simp only [firstR71, List.all_append, Bool.true_and, firstPortValues71Part0, firstPortValues71Part1]
#print axioms firstPortValues71

theorem firstPortKeys71 : firstR71.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71, List.all_append, Bool.true_and, firstPortKeys71Part0, firstPortKeys71Part1]
#print axioms firstPortKeys71

end Conjectures.Erdos.P931.FourThree
