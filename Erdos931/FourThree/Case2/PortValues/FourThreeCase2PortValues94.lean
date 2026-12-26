module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue94_0_0 : case2RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 94) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue94_0_0

theorem case2PortKey94_0_0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey94_0_0

theorem case2PortValue94_0_1 : case2RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 94) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue94_0_1

theorem case2PortKey94_0_1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey94_0_1

theorem case2PortValues94Part0 : case2R94Part0.all case2RowOk = true := by
  simp only [case2R94Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue94_0_0, case2PortValue94_0_1]
#print axioms case2PortValues94Part0

theorem case2PortKeys94Part0 : case2R94Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R94Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey94_0_0, case2PortKey94_0_1, True.intro⟩
#print axioms case2PortKeys94Part0

theorem case2PortValues94 : case2R94.all case2RowOk = true := case2PortValues94Part0
#print axioms case2PortValues94

theorem case2PortKeys94 : case2R94.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys94Part0
#print axioms case2PortKeys94

end Conjectures.Erdos.P931.FourThree
