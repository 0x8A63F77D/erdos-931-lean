module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue103_0_0 : firstRowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 103) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue103_0_0

theorem firstPortKey103_0_0 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey103_0_0

theorem firstPortValue103_0_1 : firstRowOk ((103,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 103) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue103_0_1

theorem firstPortKey103_0_1 : decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey103_0_1

theorem firstPortValue103_0_2 : firstRowOk ((103,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 103) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue103_0_2

theorem firstPortKey103_0_2 : decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey103_0_2

theorem firstPortValue103_0_3 : firstRowOk ((103,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 103) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue103_0_3

theorem firstPortKey103_0_3 : decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey103_0_3

theorem firstPortValues103Part0 : firstR103Part0.all firstRowOk = true := by
  simp only [firstR103Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue103_0_0, firstPortValue103_0_1, firstPortValue103_0_2, firstPortValue103_0_3]
#print axioms firstPortValues103Part0

theorem firstPortKeys103Part0 : firstR103Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR103Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey103_0_0, firstPortKey103_0_1, firstPortKey103_0_2, firstPortKey103_0_3, True.intro⟩
#print axioms firstPortKeys103Part0

theorem firstPortValues103 : firstR103.all firstRowOk = true := firstPortValues103Part0
#print axioms firstPortValues103

theorem firstPortKeys103 : firstR103.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys103Part0
#print axioms firstPortKeys103

end Conjectures.Erdos.P931.FourThree
