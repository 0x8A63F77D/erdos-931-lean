module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue115_0_0 : case3RowOk ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry138.1)
    (case3LookupBlock case3BlockCache 115) = 0) = true
  rw [case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue115_0_0

theorem case3PortKey115_0_0 : decide (((115,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey115_0_0

theorem case3PortValues115Part0 : case3R115Part0.all case3RowOk = true := by
  simp only [case3R115Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue115_0_0]
#print axioms case3PortValues115Part0

theorem case3PortKeys115Part0 : case3R115Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R115Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey115_0_0, True.intro⟩
#print axioms case3PortKeys115Part0

theorem case3PortValues115 : case3R115.all case3RowOk = true := case3PortValues115Part0
#print axioms case3PortValues115

theorem case3PortKeys115 : case3R115.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys115Part0
#print axioms case3PortKeys115

end Conjectures.Erdos.P931.FourThree
