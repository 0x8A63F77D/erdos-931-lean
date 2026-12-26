module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue42_0_0 : firstRowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 42) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue42_0_0

theorem firstPortKey42_0_0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey42_0_0

theorem firstPortValue42_0_1 : firstRowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 42) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue42_0_1

theorem firstPortKey42_0_1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey42_0_1

theorem firstPortValues42Part0 : firstR42Part0.all firstRowOk = true := by
  simp only [firstR42Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue42_0_0, firstPortValue42_0_1]
#print axioms firstPortValues42Part0

theorem firstPortKeys42Part0 : firstR42Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR42Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey42_0_0, firstPortKey42_0_1, True.intro⟩
#print axioms firstPortKeys42Part0

theorem firstPortValues42 : firstR42.all firstRowOk = true := firstPortValues42Part0
#print axioms firstPortValues42

theorem firstPortKeys42 : firstR42.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys42Part0
#print axioms firstPortKeys42

end Conjectures.Erdos.P931.FourThree
