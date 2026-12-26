module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue95_0_0 : firstRowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 95) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue95_0_0

theorem firstPortKey95_0_0 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey95_0_0

theorem firstPortValue95_0_1 : firstRowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 95) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue95_0_1

theorem firstPortKey95_0_1 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey95_0_1

theorem firstPortValue95_0_2 : firstRowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 95) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue95_0_2

theorem firstPortKey95_0_2 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey95_0_2

theorem firstPortValue95_0_3 : firstRowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 95) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue95_0_3

theorem firstPortKey95_0_3 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey95_0_3

theorem firstPortValues95Part0 : firstR95Part0.all firstRowOk = true := by
  simp only [firstR95Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue95_0_0, firstPortValue95_0_1, firstPortValue95_0_2, firstPortValue95_0_3]
#print axioms firstPortValues95Part0

theorem firstPortKeys95Part0 : firstR95Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR95Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey95_0_0, firstPortKey95_0_1, firstPortKey95_0_2, firstPortKey95_0_3, True.intro⟩
#print axioms firstPortKeys95Part0

theorem firstPortValues95 : firstR95.all firstRowOk = true := firstPortValues95Part0
#print axioms firstPortValues95

theorem firstPortKeys95 : firstR95.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys95Part0
#print axioms firstPortKeys95

end Conjectures.Erdos.P931.FourThree
