module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue112_0_0 : case2RowOk ((112,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 112) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue112_0_0

theorem case2PortKey112_0_0 : decide (((112,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey112_0_0

theorem case2PortValue112_0_1 : case2RowOk ((112,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 112) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue112_0_1

theorem case2PortKey112_0_1 : decide (((112,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey112_0_1

theorem case2PortValues112Part0 : case2R112Part0.all case2RowOk = true := by
  simp only [case2R112Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue112_0_0, case2PortValue112_0_1]
#print axioms case2PortValues112Part0

theorem case2PortKeys112Part0 : case2R112Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R112Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey112_0_0, case2PortKey112_0_1, True.intro⟩
#print axioms case2PortKeys112Part0

theorem case2PortValues112 : case2R112.all case2RowOk = true := case2PortValues112Part0
#print axioms case2PortValues112

theorem case2PortKeys112 : case2R112.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys112Part0
#print axioms case2PortKeys112

end Conjectures.Erdos.P931.FourThree
