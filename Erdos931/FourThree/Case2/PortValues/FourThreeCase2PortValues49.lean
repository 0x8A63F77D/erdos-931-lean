module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue49_0_0 : case2RowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 49) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue49_0_0

theorem case2PortKey49_0_0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey49_0_0

theorem case2PortValue49_0_1 : case2RowOk ((49,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 49) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue49_0_1

theorem case2PortKey49_0_1 : decide (((49,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey49_0_1

theorem case2PortValues49Part0 : case2R49Part0.all case2RowOk = true := by
  simp only [case2R49Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue49_0_0, case2PortValue49_0_1]
#print axioms case2PortValues49Part0

theorem case2PortKeys49Part0 : case2R49Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R49Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey49_0_0, case2PortKey49_0_1, True.intro⟩
#print axioms case2PortKeys49Part0

theorem case2PortValues49 : case2R49.all case2RowOk = true := case2PortValues49Part0
#print axioms case2PortValues49

theorem case2PortKeys49 : case2R49.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys49Part0
#print axioms case2PortKeys49

end Conjectures.Erdos.P931.FourThree
