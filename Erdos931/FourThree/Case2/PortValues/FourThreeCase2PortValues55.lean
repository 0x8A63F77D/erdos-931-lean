module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue55_0_0 : case2RowOk ((55,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 55) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue55_0_0

theorem case2PortKey55_0_0 : decide (((55,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey55_0_0

theorem case2PortValue55_0_1 : case2RowOk ((55,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 55) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue55_0_1

theorem case2PortKey55_0_1 : decide (((55,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey55_0_1

theorem case2PortValues55Part0 : case2R55Part0.all case2RowOk = true := by
  simp only [case2R55Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue55_0_0, case2PortValue55_0_1]
#print axioms case2PortValues55Part0

theorem case2PortKeys55Part0 : case2R55Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R55Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey55_0_0, case2PortKey55_0_1, True.intro⟩
#print axioms case2PortKeys55Part0

theorem case2PortValues55 : case2R55.all case2RowOk = true := case2PortValues55Part0
#print axioms case2PortValues55

theorem case2PortKeys55 : case2R55.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys55Part0
#print axioms case2PortKeys55

end Conjectures.Erdos.P931.FourThree
