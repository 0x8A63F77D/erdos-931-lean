module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue87_0_0 : firstRowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue87_0_0

theorem firstPortKey87_0_0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey87_0_0

theorem firstPortValue87_0_1 : firstRowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue87_0_1

theorem firstPortKey87_0_1 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey87_0_1

theorem firstPortValue87_0_2 : firstRowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue87_0_2

theorem firstPortKey87_0_2 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey87_0_2

theorem firstPortValue87_0_3 : firstRowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue87_0_3

theorem firstPortKey87_0_3 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey87_0_3

theorem firstPortValues87Part0 : firstR87Part0.all firstRowOk = true := by
  simp only [firstR87Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue87_0_0, firstPortValue87_0_1, firstPortValue87_0_2, firstPortValue87_0_3]
#print axioms firstPortValues87Part0

theorem firstPortKeys87Part0 : firstR87Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR87Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey87_0_0, firstPortKey87_0_1, firstPortKey87_0_2, firstPortKey87_0_3, True.intro⟩
#print axioms firstPortKeys87Part0

theorem firstPortValues87 : firstR87.all firstRowOk = true := firstPortValues87Part0
#print axioms firstPortValues87

theorem firstPortKeys87 : firstR87.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys87Part0
#print axioms firstPortKeys87

end Conjectures.Erdos.P931.FourThree
