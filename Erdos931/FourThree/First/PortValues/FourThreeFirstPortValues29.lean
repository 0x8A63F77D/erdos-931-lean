module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue29_0_0 : firstRowOk ((29,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 29) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue29_0_0

theorem firstPortKey29_0_0 : decide (((29,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey29_0_0

theorem firstPortValue29_0_1 : firstRowOk ((29,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 29) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue29_0_1

theorem firstPortKey29_0_1 : decide (((29,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey29_0_1

theorem firstPortValues29Part0 : firstR29Part0.all firstRowOk = true := by
  simp only [firstR29Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue29_0_0, firstPortValue29_0_1]
#print axioms firstPortValues29Part0

theorem firstPortKeys29Part0 : firstR29Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR29Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey29_0_0, firstPortKey29_0_1, True.intro⟩
#print axioms firstPortKeys29Part0

theorem firstPortValues29 : firstR29.all firstRowOk = true := firstPortValues29Part0
#print axioms firstPortValues29

theorem firstPortKeys29 : firstR29.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys29Part0
#print axioms firstPortKeys29

end Conjectures.Erdos.P931.FourThree
