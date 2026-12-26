module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue91_0_0 : firstRowOk ((91,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 91) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue91_0_0

theorem firstPortKey91_0_0 : decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey91_0_0

theorem firstPortValue91_0_1 : firstRowOk ((91,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 91) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue91_0_1

theorem firstPortKey91_0_1 : decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey91_0_1

theorem firstPortValue91_0_2 : firstRowOk ((91,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 91) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue91_0_2

theorem firstPortKey91_0_2 : decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey91_0_2

theorem firstPortValue91_0_3 : firstRowOk ((91,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 91) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue91_0_3

theorem firstPortKey91_0_3 : decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey91_0_3

theorem firstPortValue91_0_4 : firstRowOk ((91,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 91) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue91_0_4

theorem firstPortKey91_0_4 : decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey91_0_4

theorem firstPortValue91_0_5 : firstRowOk ((91,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 91) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue91_0_5

theorem firstPortKey91_0_5 : decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey91_0_5

theorem firstPortValues91Part0 : firstR91Part0.all firstRowOk = true := by
  simp only [firstR91Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue91_0_0, firstPortValue91_0_1, firstPortValue91_0_2, firstPortValue91_0_3, firstPortValue91_0_4, firstPortValue91_0_5]
#print axioms firstPortValues91Part0

theorem firstPortKeys91Part0 : firstR91Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR91Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey91_0_0, firstPortKey91_0_1, firstPortKey91_0_2, firstPortKey91_0_3, firstPortKey91_0_4, firstPortKey91_0_5, True.intro⟩
#print axioms firstPortKeys91Part0

theorem firstPortValues91 : firstR91.all firstRowOk = true := firstPortValues91Part0
#print axioms firstPortValues91

theorem firstPortKeys91 : firstR91.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys91Part0
#print axioms firstPortKeys91

end Conjectures.Erdos.P931.FourThree
