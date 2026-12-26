module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue78_0_0 : firstRowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue78_0_0

theorem firstPortKey78_0_0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey78_0_0

theorem firstPortValue78_0_1 : firstRowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue78_0_1

theorem firstPortKey78_0_1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey78_0_1

theorem firstPortValue78_0_2 : firstRowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue78_0_2

theorem firstPortKey78_0_2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey78_0_2

theorem firstPortValue78_0_3 : firstRowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue78_0_3

theorem firstPortKey78_0_3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey78_0_3

theorem firstPortValue78_0_4 : firstRowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue78_0_4

theorem firstPortKey78_0_4 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey78_0_4

theorem firstPortValue78_0_5 : firstRowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue78_0_5

theorem firstPortKey78_0_5 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey78_0_5

theorem firstPortValue78_0_6 : firstRowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue78_0_6

theorem firstPortKey78_0_6 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey78_0_6

theorem firstPortValue78_0_7 : firstRowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue78_0_7

theorem firstPortKey78_0_7 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey78_0_7

theorem firstPortValues78Part0 : firstR78Part0.all firstRowOk = true := by
  simp only [firstR78Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue78_0_0, firstPortValue78_0_1, firstPortValue78_0_2, firstPortValue78_0_3, firstPortValue78_0_4, firstPortValue78_0_5, firstPortValue78_0_6, firstPortValue78_0_7]
#print axioms firstPortValues78Part0

theorem firstPortKeys78Part0 : firstR78Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR78Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey78_0_0, firstPortKey78_0_1, firstPortKey78_0_2, firstPortKey78_0_3, firstPortKey78_0_4, firstPortKey78_0_5, firstPortKey78_0_6, firstPortKey78_0_7, True.intro⟩
#print axioms firstPortKeys78Part0

theorem firstPortValues78 : firstR78.all firstRowOk = true := firstPortValues78Part0
#print axioms firstPortValues78

theorem firstPortKeys78 : firstR78.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys78Part0
#print axioms firstPortKeys78

end Conjectures.Erdos.P931.FourThree
