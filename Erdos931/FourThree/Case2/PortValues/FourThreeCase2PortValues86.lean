module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue86_0_0 : case2RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue86_0_0

theorem case2PortKey86_0_0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey86_0_0

theorem case2PortValue86_0_1 : case2RowOk ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue86_0_1

theorem case2PortKey86_0_1 : decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey86_0_1

theorem case2PortValue86_0_2 : case2RowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue86_0_2

theorem case2PortKey86_0_2 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey86_0_2

theorem case2PortValue86_0_3 : case2RowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue86_0_3

theorem case2PortKey86_0_3 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey86_0_3

theorem case2PortValues86Part0 : case2R86Part0.all case2RowOk = true := by
  simp only [case2R86Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue86_0_0, case2PortValue86_0_1, case2PortValue86_0_2, case2PortValue86_0_3]
#print axioms case2PortValues86Part0

theorem case2PortKeys86Part0 : case2R86Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R86Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey86_0_0, case2PortKey86_0_1, case2PortKey86_0_2, case2PortKey86_0_3, True.intro⟩
#print axioms case2PortKeys86Part0

theorem case2PortValues86 : case2R86.all case2RowOk = true := case2PortValues86Part0
#print axioms case2PortValues86

theorem case2PortKeys86 : case2R86.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys86Part0
#print axioms case2PortKeys86

end Conjectures.Erdos.P931.FourThree
