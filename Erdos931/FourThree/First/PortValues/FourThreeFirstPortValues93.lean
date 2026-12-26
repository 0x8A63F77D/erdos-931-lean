module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue93_0_0 : firstRowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 93) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue93_0_0

theorem firstPortKey93_0_0 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey93_0_0

theorem firstPortValues93Part0 : firstR93Part0.all firstRowOk = true := by
  simp only [firstR93Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue93_0_0]
#print axioms firstPortValues93Part0

theorem firstPortKeys93Part0 : firstR93Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR93Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey93_0_0, True.intro⟩
#print axioms firstPortKeys93Part0

theorem firstPortValues93 : firstR93.all firstRowOk = true := firstPortValues93Part0
#print axioms firstPortValues93

theorem firstPortKeys93 : firstR93.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys93Part0
#print axioms firstPortKeys93

end Conjectures.Erdos.P931.FourThree
