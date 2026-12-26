module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue38_0_0 : firstRowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 38) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue38_0_0

theorem firstPortKey38_0_0 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey38_0_0

theorem firstPortValues38Part0 : firstR38Part0.all firstRowOk = true := by
  simp only [firstR38Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue38_0_0]
#print axioms firstPortValues38Part0

theorem firstPortKeys38Part0 : firstR38Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR38Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey38_0_0, True.intro⟩
#print axioms firstPortKeys38Part0

theorem firstPortValues38 : firstR38.all firstRowOk = true := firstPortValues38Part0
#print axioms firstPortValues38

theorem firstPortKeys38 : firstR38.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys38Part0
#print axioms firstPortKeys38

end Conjectures.Erdos.P931.FourThree
