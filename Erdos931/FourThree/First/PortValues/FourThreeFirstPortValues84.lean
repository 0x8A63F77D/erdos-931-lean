module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue84_0_0 : firstRowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue84_0_0

theorem firstPortKey84_0_0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey84_0_0

theorem firstPortValue84_0_1 : firstRowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue84_0_1

theorem firstPortKey84_0_1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey84_0_1

theorem firstPortValue84_0_2 : firstRowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue84_0_2

theorem firstPortKey84_0_2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey84_0_2

theorem firstPortValue84_0_3 : firstRowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue84_0_3

theorem firstPortKey84_0_3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey84_0_3

theorem firstPortValue84_0_4 : firstRowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue84_0_4

theorem firstPortKey84_0_4 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey84_0_4

theorem firstPortValue84_0_5 : firstRowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue84_0_5

theorem firstPortKey84_0_5 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey84_0_5

theorem firstPortValue84_0_6 : firstRowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue84_0_6

theorem firstPortKey84_0_6 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey84_0_6

theorem firstPortValue84_0_7 : firstRowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue84_0_7

theorem firstPortKey84_0_7 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey84_0_7

theorem firstPortValues84Part0 : firstR84Part0.all firstRowOk = true := by
  simp only [firstR84Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue84_0_0, firstPortValue84_0_1, firstPortValue84_0_2, firstPortValue84_0_3, firstPortValue84_0_4, firstPortValue84_0_5, firstPortValue84_0_6, firstPortValue84_0_7]
#print axioms firstPortValues84Part0

theorem firstPortKeys84Part0 : firstR84Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR84Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey84_0_0, firstPortKey84_0_1, firstPortKey84_0_2, firstPortKey84_0_3, firstPortKey84_0_4, firstPortKey84_0_5, firstPortKey84_0_6, firstPortKey84_0_7, True.intro⟩
#print axioms firstPortKeys84Part0

theorem firstPortValue84_1_0 : firstRowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue84_1_0

theorem firstPortKey84_1_0 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey84_1_0

theorem firstPortValues84Part1 : firstR84Part1.all firstRowOk = true := by
  simp only [firstR84Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue84_1_0]
#print axioms firstPortValues84Part1

theorem firstPortKeys84Part1 : firstR84Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR84Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey84_1_0, True.intro⟩
#print axioms firstPortKeys84Part1

theorem firstPortValues84 : firstR84.all firstRowOk = true := by
  simp only [firstR84, List.all_append, Bool.true_and, firstPortValues84Part0, firstPortValues84Part1]
#print axioms firstPortValues84

theorem firstPortKeys84 : firstR84.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR84, List.all_append, Bool.true_and, firstPortKeys84Part0, firstPortKeys84Part1]
#print axioms firstPortKeys84

end Conjectures.Erdos.P931.FourThree
