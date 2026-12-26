module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue36_0_0 : firstRowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 36) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue36_0_0

theorem firstPortKey36_0_0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey36_0_0

theorem firstPortValues36Part0 : firstR36Part0.all firstRowOk = true := by
  simp only [firstR36Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue36_0_0]
#print axioms firstPortValues36Part0

theorem firstPortKeys36Part0 : firstR36Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR36Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey36_0_0, True.intro⟩
#print axioms firstPortKeys36Part0

theorem firstPortValues36 : firstR36.all firstRowOk = true := firstPortValues36Part0
#print axioms firstPortValues36

theorem firstPortKeys36 : firstR36.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys36Part0
#print axioms firstPortKeys36

end Conjectures.Erdos.P931.FourThree
