module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue65_0_0 : case3RowOk ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 65) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue65_0_0

theorem case3PortKey65_0_0 : decide (((65,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey65_0_0

theorem case3PortValues65Part0 : case3R65Part0.all case3RowOk = true := by
  simp only [case3R65Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue65_0_0]
#print axioms case3PortValues65Part0

theorem case3PortKeys65Part0 : case3R65Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R65Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey65_0_0, True.intro⟩
#print axioms case3PortKeys65Part0

theorem case3PortValues65 : case3R65.all case3RowOk = true := case3PortValues65Part0
#print axioms case3PortValues65

theorem case3PortKeys65 : case3R65.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys65Part0
#print axioms case3PortKeys65

end Conjectures.Erdos.P931.FourThree
