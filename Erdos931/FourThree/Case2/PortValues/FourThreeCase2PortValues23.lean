module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue23_0_0 : case2RowOk ((23,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 23) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue23_0_0

theorem case2PortKey23_0_0 : decide (((23,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey23_0_0

theorem case2PortValue23_0_1 : case2RowOk ((23,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 23) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue23_0_1

theorem case2PortKey23_0_1 : decide (((23,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey23_0_1

theorem case2PortValue23_0_2 : case2RowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 23) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue23_0_2

theorem case2PortKey23_0_2 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey23_0_2

theorem case2PortValue23_0_3 : case2RowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 23) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue23_0_3

theorem case2PortKey23_0_3 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey23_0_3

theorem case2PortValues23Part0 : case2R23Part0.all case2RowOk = true := by
  simp only [case2R23Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue23_0_0, case2PortValue23_0_1, case2PortValue23_0_2, case2PortValue23_0_3]
#print axioms case2PortValues23Part0

theorem case2PortKeys23Part0 : case2R23Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R23Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey23_0_0, case2PortKey23_0_1, case2PortKey23_0_2, case2PortKey23_0_3, True.intro⟩
#print axioms case2PortKeys23Part0

theorem case2PortValues23 : case2R23.all case2RowOk = true := case2PortValues23Part0
#print axioms case2PortValues23

theorem case2PortKeys23 : case2R23.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys23Part0
#print axioms case2PortKeys23

end Conjectures.Erdos.P931.FourThree
