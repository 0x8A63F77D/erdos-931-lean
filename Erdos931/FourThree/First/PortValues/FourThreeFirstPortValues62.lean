module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue62_0_0 : firstRowOk ((62,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 62) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue62_0_0

theorem firstPortKey62_0_0 : decide (((62,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey62_0_0

theorem firstPortValues62Part0 : firstR62Part0.all firstRowOk = true := by
  simp only [firstR62Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue62_0_0]
#print axioms firstPortValues62Part0

theorem firstPortKeys62Part0 : firstR62Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR62Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey62_0_0, True.intro⟩
#print axioms firstPortKeys62Part0

theorem firstPortValues62 : firstR62.all firstRowOk = true := firstPortValues62Part0
#print axioms firstPortValues62

theorem firstPortKeys62 : firstR62.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys62Part0
#print axioms firstPortKeys62

end Conjectures.Erdos.P931.FourThree
